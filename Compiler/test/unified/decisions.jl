# This file is a part of Julia. License is MIT: https://julialang.org/license

# Does `decide!` decide what `assemble_inline_todo!` decides on the exported `IRCode` of the same body? Compares them
# statement by statement: what the statement becomes, its flags, the rows before it, what is to be inlined, and the edges.
# The two share the code that reads the call info, but not what reads and changes the body. Needs `passlib.jl`.

using .Compiler: Argument, CallInfo, InlineCallee, InvokeCase, ConstantCase, NoCallInfo, PiNode, SSAValue, UnionSplit

struct Decisions
    code::IRCode                # after today's code
    n::Int                      # so many statements were there before
    before::Vector{Any}         # they, without the changes
    x::UnifiedIR.Layout
    p::Plan
    added::Vector{Int}          # the rows of the plan but for each `refine`, in the order of today's
    found::Vector{String}
end

function todaystmt(z::Decisions, s::Int)
    s <= z.n && return z.code.stmts.stmt[s]
    return z.code.new_nodes.stmts.stmt[s-z.n]
end
isvalue(@nospecialize(x)) = !(x isa Union{Expr,PiNode,Core.PhiNode,Core.PhiCNode,Core.UpsilonNode,Core.GotoNode,Core.GotoIfNot,
    Core.ReturnNode,Core.EnterNode})
# An argument of today's code: a call that has become a value stands for that.
function today(z::Decisions, @nospecialize(a))
    while a isa SSAValue
        a.id <= z.n && !(z.before[a.id] isa Expr) && return a
        b = todaystmt(z, a.id)
        isvalue(b) || return a
        a = b
    end
    return a
end
# An operand after the plan, written as an argument of today's code.
function ours(z::Decisions, y::Operand)
    p, m = z.p, nrows(z.p.ir.body)
    y = resolve(p, y)
    while isrow(y) && rowof(y) > m && kind(p, rowof(y)) === K_REFINE # `forwardvalue!` makes them
        y = operand(p, rowof(y), 1)
    end
    isrow(y) && rowof(y) > m && return SSAValue(z.n + findfirst(==(rowof(y)), z.added))
    issparam(y) && return Expr(:static_parameter, sparamof(y))
    isrow(y) && return today(z, z.x.value[rowof(y)])
    isliteral(y) && return QuoteNode(literal(p, y))
    return literal(p, y)
end
function samearg(z::Decisions, @nospecialize(a), @nospecialize(b))
    a, b = map((a, b)) do x
        x isa SSAValue && x.id <= z.n && Meta.isexpr(todaystmt(z, x.id), :static_parameter) && z.x.row[x.id] == 0 && return todaystmt(z, x.id)
        x isa QuoteNode && return Core.Const(x.value)
        x isa Union{SSAValue,Argument,Expr,Core.BindingPartition} && return x
        x isa GlobalRef && return isconst(x) ? Core.Const(getglobal(x.mod, x.name)) : x
        return Core.Const(x)
    end
    return a isa Expr && b isa Expr ? a.head === b.head && length(a.args) == length(b.args) && all(k -> a.args[k] == b.args[k], eachindex(a.args)) : a === b || a == b && !(a isa Core.Const)
end

const EXPRHEADS = Dict(K_CALL => :call, K_INVOKE => :invoke, K_INVOKE_MODIFY => :invoke_modify, K_NEW => :new, K_SPLATNEW => :splatnew,
    K_NEW_OPAQUE_CLOSURE => :new_opaque_closure, K_FOREIGNCALL => :foreigncall)
function samestmt(z::Decisions, d::Int, @nospecialize(stmt))
    p = z.p
    k = kind(p, d)
    haskey(EXPRHEADS, k) || return true # `decide!` does not touch it
    stmt isa Expr && stmt.head === EXPRHEADS[k] || return false
    args = Any[ours(z, y) for y in operands(p, d)]
    given = map(a -> today(z, a), stmt.args)
    if k === K_INVOKE || k === K_INVOKE_MODIFY
        popfirst!(given) === UnifiedIR.auxvalue(p, d) || return false
    elseif k === K_FOREIGNCALL
        fixed = UnifiedIR.auxvalue(p, d).args
        for q in 1:5
            x = popfirst!(given)
            fixed[q] === UnifiedIR.HOLE ? (samearg(z, x, popfirst!(args)) || return false) : fixed[q] == x || return false
        end
    end
    return length(args) == length(given) && all(q -> samearg(z, args[q], given[q]), eachindex(args))
end

sameitem(a::InlineCallee, b::InlineCallee) = a.mi === b.mi && nrows(a.ir.body) == nrows(b.ir.body) && a.nargs == b.nargs && a.isva == b.isva
sameitem(a::InvokeCase, b::InvokeCase) = a.invoke === b.invoke && a.effects === b.effects && a.info === b.info
sameitem(a::ConstantCase, b::ConstantCase) = a.val === b.val
sameitem(a::UnionSplit, b::UnionSplit) = a.handled_all_cases == b.handled_all_cases && a.fully_covered == b.fully_covered && a.atype == b.atype &&
    length(a.cases) == length(b.cases) && all(q -> a.cases[q].sig == b.cases[q].sig && sameitem(a.cases[q].item, b.cases[q].item), eachindex(a.cases))
sameitem(a, b) = false

"""
    decisions(ir, inlining; also=nothing) -> (; differences, inlined, split, inserted, changed)

Runs both on a copy of `ir`, the body before inlining. `differences` holds one text for each, `KIND: details`. `also(p, state)`
runs after `decide!`: a test breaks something there.
"""
function decisions(ir::IR, inlining::Compiler.InliningState; also=nothing)
    code = Compiler.export_ircode(ir)
    x = UnifiedIR.layout(ir, true)
    before = Any[s isa Expr ? copy(s) : s for s in code.stmts.stmt]
    states = map(_ -> Compiler.InliningState(copy(inlining.edges), inlining.interp, inlining.opt_cache, true), (1, 2))
    old = Compiler.assemble_inline_todo!(code, states[1])
    state = PassState(optimizer_lattice(inlining.interp), states[2])
    p = Plan(copy(ir), state)
    decide!(p, state)
    also === nothing || also(p, state)
    n, m = length(code.stmts), nrows(ir.body)
    added = [d for d in m+1:UnifiedIR.nnumbers(p) if kind(p, d) !== K_REFINE]
    z = Decisions(code, n, before, x, p, added, String[])
    say(kind, s, xs...) = push!(z.found, string(kind, ": ", s, " ", xs...))
    # the todo lists, by today's numbers
    number(d) = d > m ? n + findfirst(==(d), added) : z.x.value[d].id
    new = Dict(number(d) => item for (d, item) in state.todo)
    length(new) == length(old) || say("todo", length(new), "instead of ", length(old))
    for (s, item) in old
        haskey(new, s) && sameitem(new[s], item) || say("item", s, todaystmt(z, s), " ", item, " ", get(new, s, nothing))
    end
    # the statements
    nnew = length(code.new_nodes.stmts)
    nnew == length(added) || say("inserted", nnew, "today, now ", length(added))
    for s in 1:n+min(nnew, length(added))
        d = s > n ? added[s-n] : Int(x.row[s])
        d == 0 && continue
        inst = code[SSAValue(s)]
        stmt, type, flag, info = inst[:stmt], inst[:type], inst[:flag], inst[:info]
        s <= n && (!(before[s] isa Expr) || UnifiedIR.isterminator(kind(p, d))) && continue # a `leave` belongs to an `exit`
        if UnifiedIR.isdropped(p, d)
            isvalue(stmt) && samearg(z, today(z, SSAValue(s)), ours(z, rowval(d))) || say("value", s, stmt, " now ", ours(z, rowval(d)))
            continue
        end
        samestmt(z, d, stmt) || say("statement", s, stmt, " now ", kind(p, d), " ", Any[ours(z, y) for y in operands(p, d)])
        type === Compiler.rowtype(p, d) || say("type", s, stmt)
        flag == rowflag(p, d) || say("flag", s, stmt, " ", string(flag, base=2), " now ", string(rowflag(p, d), base=2))
        info === Compiler.callinfo(p, d) || say("info", s, stmt, typeof(info))
        s <= n || code.new_nodes.info[s-n].pos == (y = UnifiedIR.addedrow(p, d); z.x.value[Int(y.place)].id) || say("place", s, stmt)
    end
    # Statements that are no expressions get flags too, and a branch.
    for s in 1:n
        d = Int(x.row[s])
        (d == 0 || before[s] isa Union{Expr,Core.GotoNode,Core.UpsilonNode}) && continue
        code.stmts.flag[s] == rowflag(p, d) || say("other flag", s, before[s], " ", string(code.stmts.flag[s], base=2), " now ", string(rowflag(p, d), base=2))
    end
    a, b = states[1].edges, states[2].edges
    length(a) == length(b) && all(k -> a[k] === b[k] || a[k] == b[k], eachindex(a)) || say("edges", 0, length(a), " and ", length(b))
    return (; differences=z.found, inlined=count(((_, y),) -> y isa InlineCallee, state.todo), split=count(((_, y),) -> y isa UnionSplit, state.todo),
        inserted=length(added), changed=!isempty(p))
end
"The body of `mi` before inlining, and the state for it."
function beforeinlining(mi::Core.MethodInstance)
    opt = inferred(mi)
    opt === nothing && return nothing
    ir = passesinparts(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt, Compiler.STAGE_IMPORT)
    return ir, Compiler.InliningState(opt.inlining.edges, opt.inlining.interp, opt.inlining.opt_cache, true)
end
