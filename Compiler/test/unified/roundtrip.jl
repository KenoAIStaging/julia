# This file is a part of Julia. License is MIT: https://julialang.org/license

# Import, export and the interpreter against each other: from regions to jumps and back, and code
# that inference and the optimizer made.

include("setup.jl")
include("parser.jl")
include("interpreter.jl")
include("programs.jl")
include("compile.jl")

using .Compiler: export_codeinfo, export_ircode, import_ircode, import_ssa, verify_ir

shown(ir::IR) = sprint(show, MIME"text/plain"(), ir)

"The body after a way to goto form and back."
throughcodeinfo(ir::IR) = (src = UnifiedIR.export_codeinfo(ir, like(ir)); UnifiedIR.import_ssa(src, src.slottypes, nothing))
function throughircode(ir::IR)
    code = export_ircode(ir)
    verify_ir(code)
    return import_ircode(code)
end

@testset "random programs" begin
    for seed in 1:300
        rng = Xoshiro(seed)
        ir = randomprogram(rng, rand(rng, 5:60); self=true)
        args = Any[nothing, rand(rng, 0:9), rand(rng, 0:9)]
        out = interpret(ir, args)
        @test out.kind in (:returned, :threw)
        for trip in (throughcodeinfo, throughircode)
            new = trip(ir)
            @test isempty(verify(new))
            d = difference(out, interpret(new, args))
            d === nothing || println(shown(shrink(x -> difference(interpret(x, args), interpret(trip(x), args)) !== nothing, ir)), d)
            @test d === nothing
        end
        f = compile(ir)
        @test difference(out, outcome(() -> f(args[2], args[3]))) === nothing
    end
    # Code generation has to know that a handler sees what the body wrote into an object: nothing here says so.
    ir = parse_ir("""
        func(%f, %x::Int) {
          %r = new Base.RefValue{Int}(%x)::Base.RefValue{Int}
          try ^T (undef) {
            call setfield!(%r, :x, 21)
            call mayfail(%x)
            call setfield!(%r, :x, 5)
            exit ^T
          } catch {
            param %e
            exit ^T
          }
          %y = call getfield(%r, :x)::Int
          return %y
        }""")
    f = compile(ir)
    @test [f(x) for x in 0:4] == [interpret(ir, Any[nothing, x]).value for x in 0:4] == [21, 5, 5, 21, 5]
end

const CALLS = Any[
    (gcd, 12, 18), (string, 1, "a", 2.5), (sort, [3, 1, 2]), (parse, Int, "123"), (parse, Int, "12x"), (tryparse, Float64, "1.5"),
    (sin, 1.0), (hash, "abc", UInt(1)), (div, 1, 0), (collect, 1:4), (reverse, "abc"), (split, "a b c", " "),
    (join, ["a", "b"], ","), (replace, "abcabc", "b" => "x"), (push!, [1], 2), (getindex, [1, 2], 5),
    (repr, (1, "x", :a)), (powermod, 3, 100, 7), (digits, 1234), (Dict, 1 => 2, 3 => 4), (lowercase, "ABC"),
    (sprint, show, [1, 2]), (unique, [1, 1, 2]), (vcat, [1], [2, 3]), (round, 2.5), (Int8, 300), (rationalize, 0.75)]

@testset "code of Base, with its types and flags" begin
    nrun = 0
    for (f, args...) in CALLS, optimize in (false, true)
        types = Base.typesof(args...)
        code, = only(Base.code_ircode(f, types; optimize_until = optimize ? nothing : "CC: COMPACT_1"))
        ir = import_ircode(code)
        @test isempty(verify(ir))
        again = throughircode(ir)
        @test isempty(verify(again))
        expected = outcome(() -> f(deepcopy(args)...))
        m = which(f, types)
        given = Any[f, deepcopy(args)...]
        m.isva && (given = Any[given[1:m.nargs-1]..., Tuple(given[m.nargs:end])])
        for x in (ir, again)
            out = interpret(x, deepcopy(given); foreign=compiled())
            @test out.kind in (:returned, :threw)
            @test difference(expected, out) === nothing
            nrun += out.kind === :returned
        end
    end
    @test nrun > 80
end

@testset "worlds, and what a call or an assignment to a global was resolved to" begin
    infos(code) = Set(x for x in code.stmts.info if x !== Compiler.NoCallInfo())
    for (f, types) in ((Core._setparser!, (Function,)), (gcd, (Int, Int)))
        code, = only(Base.code_ircode(f, types))
        ir = import_ircode(code)
        new = export_ircode(ir)
        @test ir.valid_worlds == new.valid_worlds == code.valid_worlds
        @test infos(code) == infos(new)
        @test !isempty(infos(code))
    end
end

############################
# nothing is lost on the way
############################

# Every row, and then every statement, gets a type, a flag, a location and call info of its own.
# So it shows if one is lost, or is that of another row.

struct RowInfo <: Compiler.CallInfo
    row::Int
end
marktype(i::Int) = Tuple{Val{i}}
markflag(i::Int) = 0x80000000 | i % UInt32
marklocation(i::Int) = (Int32(i), Int32(i + 1), Int32(7))

"Rows of which kind stand for the statement `x`, and are made from it."
function kindsof(@nospecialize x)
    x isa Core.PhiNode && return (K_OUT, K_PARAM)
    x isa Core.PhiCNode && return (K_PARAM,)
    x isa Core.UpsilonNode && return (K_STASH, K_TRY) # those before the `enter` give the `try` its operands
    x isa Core.PiNode && return (K_REFINE, K_OUT, K_PARAM)
    x isa Core.EnterNode && return (K_TRY,)
    x isa Core.GotoIfNot && return (K_IF,)
    x isa Core.GotoNode && return (K_EXIT, K_CONTINUE, K_IF, K_TRY)
    x isa Core.ReturnNode && return isdefined(x, :val) ? (K_RETURN,) : (K_UNREACHABLE,)
    x isa Union{GlobalRef,Core.BindingPartition} && return (K_GETGLOBAL,)
    x isa Expr || return (K_REFINE,)
    x.head in (:leave, :pop_exception) && return (K_EXIT, K_CONTINUE, K_RETURN)
    x.head === :the_exception && return (K_PARAM,)
    x.head === :static_parameter && return (K_SPARAM,)
    x.head === :isdefined && return (K_SPARAM_ISDEFINED,)
    x.head === :(=) && return (K_SETGLOBAL,)
    return (KINDNAMES[String(x.head)],)
end
isjump(@nospecialize x) = x isa Core.GotoNode || Meta.isexpr(x, (:leave, :pop_exception))
jumpflag(@nospecialize x) = Meta.isexpr(x, :leave) ? Compiler.IR_FLAG_NOUB :
    Compiler.IR_FLAG_CONSISTENT | Compiler.IR_FLAG_NOTHROW | Compiler.IR_FLAG_NOUB

"What is wrong with the statements that the export makes for the rows of `ir`."
function lostinexport(ir::IR)
    ir = copy(ir)
    b = ir.body
    for i in 1:nrows(b)
        s = b.stmts[i]
        b.stmts[i] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, marklocation(i))
        settype!(ir, i, marktype(i))
        setflag!(ir, i, markflag(i))
        setinfo!(ir, i, RowInfo(i))
    end
    code = export_ircode(ir).stmts
    src = UnifiedIR.export_codeinfo(ir, like(ir))
    wrong = Any[]
    for s in 1:length(code)
        x = code.stmt[s]
        loc = Tuple(code.line[3s-2:3s])
        i = Int(loc[1])
        # both forms say the same
        src.ssavaluetypes[s] === code.type[s] && src.ssaflags[s] === code.flag[s] &&
            Compiler.getdebugidx(src.debuginfo, s) === loc || push!(wrong, (s, x, "not in both"))
        if i == 0 # between two blocks, or at the start
            x === nothing || Meta.isexpr(x, :static_parameter) || push!(wrong, (s, x, "no location"))
            continue
        end
        loc === marklocation(i) && kind(b, i) in kindsof(x) || push!(wrong, (s, x, loc))
        code.info[s] === RowInfo(i) || push!(wrong, (s, x, code.info[s]))
        code.flag[s] === (isjump(x) ? jumpflag(x) : markflag(i)) || push!(wrong, (s, x, code.flag[s]))
        type = code.type[s]
        if x isa Core.UpsilonNode
            isdefined(x, :val) ? type !== Union{} : type === Union{}
        elseif isjump(x) || x isa Union{Core.EnterNode,Core.GotoIfNot}
            type === Any
        else
            type === (x === Core.ReturnNode() ? Union{} : marktype(i)) || isbackphi(ir, code, s)
        end || push!(wrong, (s, x, type))
    end
    return wrong
end

"Is statement `s` one more phi node for a parameter of a loop, before the jump back, and of the type of all its values?"
function isbackphi(ir::IR, code, s::Int)
    x = code.stmt[s]
    x isa Core.PhiNode && isloop(ir.body, owner(ir.body, regionof(ir.body, Int(code.line[3s-2])))) || return false
    return all(k -> isassigned(x.values, k) && (v = x.values[k]; (v isa Core.SSAValue ? code.type[v.id] : typeof(v)) === code.type[s]), eachindex(x.values))
end

"What is wrong with the rows that the import makes for the statements of `code`."
function lostinimport(code::Compiler.IRCode)
    code = Compiler.copy(code)
    stmts = code.stmts
    n = length(stmts)
    for s in 1:n
        stmts.type[s] = marktype(s)
        stmts.flag[s] = markflag(s)
        stmts.info[s] = RowInfo(s)
        stmts.line[3s-2:3s] .= marklocation(s)
    end
    ir = import_ircode(code)
    b = ir.body
    made = falses(n)
    wrong = Any[]
    for i in length(params(b, 1))+1:nrows(b)
        k = kind(b, i)
        loc = location(b, i)
        s = Int(loc[1])
        if s == 0
            # Only the import itself needed these: for the results of a `block`, and where nothing follows.
            k in (K_BLOCK, K_UNREACHABLE) || k === K_ANYLOOP && !isloop(b, i) || k === K_EXIT && length(regionrows(b, regionof(b, i))) == 1 ||
                push!(wrong, (i, k, "no location"))
            continue
        end
        x = stmts.stmt[s]
        loc === marklocation(s) || push!(wrong, (i, k, loc))
        k in (K_EXIT, K_CONTINUE, K_ANYLOOP, K_BLOCK) && continue # the last or the first statement of a block
        if k in (K_OUT, K_PARAM) && rowflag(ir, i) === UnifiedIR.FLAGS_VALUE
            # An exception, or the value of a statement that has to be carried to where its use stands. The
            # location is that of the block. The type is that of the statement; `Any` if nothing uses the exception.
            T = rowtype(ir, i)
            T === Any ? i == first(params(b, regionof(b, i))) : T in marktype.(1:n) || push!(wrong, (i, k, T))
            continue
        end
        made[s] = true
        k in kindsof(x) || x isa Core.PhiNode && k === K_REFINE || push!(wrong, (i, k, x))
        rowflag(ir, i) === markflag(s) || push!(wrong, (i, k, rowflag(ir, i)))
        type = k in (K_IF, K_TRY) ? Any : k === K_UNREACHABLE ? Union{} : marktype(s)
        rowtype(ir, i) === type || push!(wrong, (i, k, rowtype(ir, i)))
        hasinfo = !(k in (K_IF, K_TRY, K_RETURN, K_UNREACHABLE, K_STASH, K_OUT, K_PARAM, K_REFINE))
        rowinfo(ir, i) === (hasinfo ? RowInfo(s) : nothing) || push!(wrong, (i, k, rowinfo(ir, i)))
    end
    for s in 1:n
        x = stmts.stmt[s]
        Meta.isexpr(x, :the_exception) && (made[s] = marktype(s) in ir.type)
        made[s] || isjump(x) || x === nothing || x isa Core.UpsilonNode ||
            x isa Core.PhiNode && length(x.edges) == 1 || push!(wrong, (s, x, "no row"))
    end
    return wrong
end

@testset "nothing is lost" begin
    for seed in 1:150
        rng = Xoshiro(seed)
        ir = randomprogram(rng, rand(rng, 5:60); self=true)
        @test isempty(lostinexport(ir))
        @test isempty(lostinimport(export_ircode(ir)))
    end
end

"The exported statements, with the edges of a phi node in order."
sortedcode(ir::IR, src::Core.CodeInfo) = map(export_codeinfo(ir, src).code) do x
    x isa Core.PhiNode || return x
    p = sortperm(x.edges)
    return (x.edges[p], [isassigned(x.values, k) ? x.values[k] : Undefined() for k in p])
end

@testset "a jump does not make a function throw" begin
    branches(x::Int) = (y = 0; while x > 0; y = y + (iseven(x) ? 1 : 2); x -= 1; end; y)
    code = only(Base.code_ircode(branches, (Int,)))[1]
    new = export_ircode(import_ircode(code))
    @test any(x -> isa(x, Core.GotoNode), new.stmts.stmt)
    for ir in (code, new)
        @test all(flag -> Compiler.has_flag(flag, Compiler.IR_FLAG_NOTHROW | Compiler.IR_FLAG_NOUB), ir.stmts.flag)
    end
end

@testset "what the optimizer left in the image" begin
    nbodies = nsettled = 0
    # Which bodies an image holds depends on the passes that made it, so this is one test for all, not some for each.
    bad = Pair{Core.MethodInstance,String}[]
    for f in (sort!, print, parse, convert, Base.cconvert, lock, read), m in methods(f), mi in Base.specializations(m)
        code = isdefined(mi, :cache) ? mi.cache : nothing
        code isa Core.CodeInstance && code.inferred isa String || continue
        src = Base._uncompressed_ir(code, code.inferred)
        ir = import_ssa(src, mi)
        isempty(verify(ir)) || push!(bad, mi => "the import is not valid")
        isempty(lostinexport(ir)) || push!(bad, mi => "lost in the export")
        isempty(lostinimport(Compiler.inflate_ir(src, mi))) || push!(bad, mi => "lost in the import")
        new = export_ircode(ir)
        verify_ir(new)
        again = import_ircode(new)
        isempty(verify(again)) || push!(bad, mi => "the second import is not valid")
        nsettled += isequal(sortedcode(ir, src), sortedcode(again, src))
        nbodies += 1
    end
    @test isempty(bad)
    @test nbodies > 100
    # The first way out settles the form. Later ones change at most the place of a few jumps.
    @test nsettled > 0.99nbodies
end
