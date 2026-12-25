# This file is a part of Julia. License is MIT: https://julialang.org/license

# Globals that a body reads and writes. The pass on `IRCode` says what is right: the same code, edges and worlds. And the
# functions run, also with their code interpreted.

include("passlib.jl")

using .UnifiedIR: drop!, forward!

module Globals
    module Inner
        export typed, constant, unassigned, untyped, declared
        global typed::Int = 1
        global unassigned::Int
        const constant = [1, 2]
        untyped = 3
        global declared # with neither type nor value
        const old = Ref(4)
        global oldtyped::Int = 5
        Base.deprecate(Inner, :old)
        Base.deprecate(Inner, :oldtyped)
        libname() = "libjulia-internal"
        const lib = "libjulia-internal"
        const oldlib = "libjulia-internal"
        Base.deprecate(Inner, :oldlib)
    end
    using .Inner
    using .Inner: lib
    global g::Int = 0
    global s::Union{Symbol,Nothing} = :x
    global nothingyet::Int
    global untypedhere = 1
    const box = Ref(0)
    const M = @__MODULE__
    const ORDER = :acquire
    const OP = +

    reads() = (g, nothingyet)
    imports() = (typed, constant, untyped, isdefinedglobal(M, :declared) && declared)
    importundefined() = unassigned
    ordered() = (getglobal(M, :g), getglobal(M, :g, :acquire), getglobal(M, :g, ORDER), getglobal(M, :g, :unordered), getglobal(M, :box), getglobal(Inner, :typed))
    unknownorder(o) = getglobal(M, :g, o)
    fields() = (getfield(M, :g), getfield(Inner, :constant))
    unknownname(x) = getglobal(M, x)
    deprecated() = (getglobal(Inner, :old), getglobal(Inner, :oldtyped))
    defined() = (isdefinedglobal(M, :nothingyet), isdefinedglobal(M, :nothingyet, true, :acquire), isdefined(M, :nothingyet),
        isdefinedglobal(M, :nothingyet, false), isdefinedglobal(M, :typed), isdefinedglobal(M, :notthere))
    definedorder(o) = isdefinedglobal(M, :nothingyet, true, o)
    function sets(x)
        y = setglobal!(M, :g, x)
        global g = x + 1
        setglobal!(M, :g, x, :release)
        setglobal!(M, :untypedhere, y)
        return y
    end
    setsorder(x, o) = setglobal!(M, :g, x, o)
    @eval setsnothing(x) = setglobal!(M, :g, x, $nothing)
    setswrong(x) = (setglobal!(M, :g, x); g)
    setsimported(x) = setglobal!(M, :typed, x)
    setsdeprecated(x) = setglobal!(Inner, :oldtyped, x)
    swaps(x) = (swapglobal!(M, :g, x), swapglobal!(M, :g, x, :acquire_release))
    replaces(x, y) = (replaceglobal!(M, :g, x, y), replaceglobal!(M, :g, y, x, :acquire_release), replaceglobal!(M, :g, x, y, :acquire_release, :monotonic))
    onces(x) = (setglobalonce!(M, :g, x), setglobalonce!(M, :g, x, :release), setglobalonce!(M, :g, x, :acquire_release, :monotonic))
    modifies(x) = (modifyglobal!(M, :g, +, x), modifyglobal!(M, :g, OP, x, :acquire_release))
    modifiesany(op, x) = modifyglobal!(M, :g, op, x)
    modifiesimported(x) = modifyglobal!(M, :typed, +, x)
    writesconstant() = (box[] = 1; box[] += length(constant); box)
    twice() = g + g
    called() = OP(1, 2) + ccall((:jl_cpu_threads, "libjulia-internal"), Cint, ()) * 0
    foreign() = ccall((:jl_cpu_threads, lib), Cint, ())
    foreigndeprecated() = ccall((:jl_cpu_threads, Inner.oldlib), Cint, ())
    foreignaddress() = cglobal((:jl_n_threads, lib)) != C_NULL
    joins(c) = (x = c ? box : constant; y = c ? M : Inner; (x, y))
    function catches(x)
        y = 0
        try
            y = g
            nothingyet
        catch
            y += g
        end
        return y + x
    end
    generates(x) = (y for y in x if y > 0) # `identity` is an operand of `new`, and there is no call
    function atop()
        global madehere = 1
        return g
    end
end

"Code, edges and worlds with this pass and no other. What is behind it: the constant reads become operands, as after any pass."
function resolved(@nospecialize(f), @nospecialize(types), how::Symbol)
    opt = inferred(calledinstance(f, types))
    nedges = length(opt.inlining.edges)
    ir = withpasses(; globals=how) do
        # `:today` puts the body through `IRCode` and back, so both do
        through_ircode(identity, passesinparts(Compiler.convert_to_ircode!(opt.src, opt), opt.src, opt))
    end
    code = Compiler.compact!(Compiler.export_ircode(ir))
    Compiler.verify_ir(code)
    return (; stmts=code.stmts.stmt, types=code.stmts.type, flags=code.stmts.flag, lines=code.stmts.line,
        worlds=(code.valid_worlds, Compiler.world_range(opt.src)), edges=Set{Any}(opt.inlining.edges[nedges+1:end])), length(opt.inlining.edges) - nedges
end
sameresult(a, b) = all(k -> k === :stmts ? string(a.stmts) == string(b.stmts) : isequal(a[k], b[k]), keys(a))
iscallof(x, f) = Meta.isexpr(x, (:call, :invoke_modify)) && x.args[x.head === :call ? 1 : 2] === GlobalRef(Core, f)
"How many of the statements are reads by name or partition, assignments, and calls of each `Core.*_partition`."
function accesses(stmts)
    n = Dict{Symbol,Int}()
    add(k) = n[k] = get(n, k, 0) + 1
    for x in stmts
        x isa GlobalRef && add(:name)
        x isa Core.BindingPartition && add(:partition)
        Meta.isexpr(x, :(=)) && add(:assign)
        for f in (:getglobal, :setglobal, :swapglobal, :replaceglobal, :modifyglobal, :setglobalonce, :isdefinedglobal)
            iscallof(x, Symbol(f, :_partition)) && add(f)
        end
        iscallof(x, :depwarn_binding) && add(:depwarn)
    end
    return n
end
const I = Int
# function, types, what must be there
const CASES = Any[
    (:reads, (), (; partition=2)),
    (:imports, (), (; getglobal=2, name=1)),                      # `constant` is an operand
    (:importundefined, (), (; getglobal=1)),
    (:ordered, (), (; partition=1, getglobal=5)),
    (:unknownorder, (Symbol,), (; getglobal=1)),
    (:fields, (), (; partition=1, isdefinedglobal=0)),
    (:unknownname, (Symbol,), (;)),
    (:deprecated, (), (; getglobal=2, depwarn=2)),
    (:defined, (), (; isdefinedglobal=4)),
    (:definedorder, (Symbol,), (; isdefinedglobal=1)),
    (:sets, (I,), (; assign=3, setglobal=1)),
    (:setsorder, (I, Symbol), (; setglobal=1)),
    (:setsnothing, (I,), (; setglobal=1)),
    (:setswrong, (Any,), (; assign=1, partition=1)),
    (:setsimported, (I,), (;)),
    (:setsdeprecated, (I,), (; assign=1, depwarn=1)),
    (:swaps, (I,), (; swapglobal=2)),
    (:replaces, (I, I), (; replaceglobal=3)),
    (:onces, (I,), (; setglobalonce=3)),
    (:modifies, (I,), (; modifyglobal=2)),
    (:modifiesany, (Function, I), (; modifyglobal=1)),
    (:modifiesimported, (I,), (;)),
    (:writesconstant, (), (;)),
    (:twice, (), (; partition=2)),
    (:called, (), (;)),
    (:foreign, (), (;)),
    (:foreigndeprecated, (), (;)),
    (:foreignaddress, (), (;)),
    (:joins, (Bool,), (;)),
    (:catches, (I,), (; partition=3)),
    (:generates, (Vector{I},), (;)),
    (:atop, (), (;)),
]

@testset "$name" for (name, types, want) in CASES
    f = getfield(Globals, name)
    new, n = resolved(f, types, :new)
    old, nold = resolved(f, types, :today)
    ok = sameresult(new, old)
    ok || foreach(println, (name, new, old))
    @test ok
    @test n == nold # one for each binding that is read, and one for each that is written
    found = accesses(new.stmts)
    foreach(k -> @test((k, get(found, k, 0)) == (k, want[k])), keys(want))
end

@testset "they run" begin
    fresh() = (Core.setglobal!(Globals, :g, 7); Core.setglobal!(Globals.Inner, :typed, 1);
        Globals.box[] = 0; Core.setglobal!(Globals, :untypedhere, 1))
    result(f, args...) = (fresh(); r = outcome(() -> f(args...)); (r.kind, r.value isa Exception ? typeof(r.value) : r.value, Globals.g, Globals.Inner.typed, Globals.box[], Globals.untypedhere))
    values = Dict(I => 3, Bool => true, Symbol => :acquire, Any => 3, Function => *, Vector{I} => [1, -2])
    for (name, types, _) in CASES
        name === :unknownname && continue
        # these throw with `--depwarn=error`, the compiler already where it looks up the target of a `ccall`
        Base.JLOptions().depwarn == 2 && name in (:deprecated, :setsdeprecated, :foreigndeprecated) && continue
        f = getfield(Globals, name)
        args = map(T -> values[T], types)
        want = result(f, args...)
        for how in (:new, :none), stage in (3, 4)
            # `typeof(f)` has no fields, so the code can run without its function
            ir = withpasses(() -> optimized(f, types, stage); globals=how)
            g = compile(ir)
            @test isequal(result(g, args...), want)
        end
    end
    @test result(Globals.setswrong, "x")[1:3] == (:threw, TypeError, 7)
    ir = withpasses(() -> optimized(Globals.setswrong, (Any,)); globals=:new)
    @test result(compile(ir), "x")[1:3] == (:threw, TypeError, 7)
end

@testset "what a plan did before counts" begin
    opt = inferred(calledinstance(Globals.twice, ()))
    state = PassState(opt)
    ref(name) = GlobalRef(Globals, name)
    ir = parse_ir("func(%f) {\n %a = call tuple(1, 2)\n %b = call getglobal(%a, :g)\n %c = call tuple(%a)\n return %c\n}")
    ir.valid_worlds = Compiler.world_range(opt.src)
    p = Plan(ir, state)
    # the module is known only now, and an operand is a global only now
    @test forward!(p, 2, UnifiedIR.globalval!(p, ref(:M)))
    drop!(p, 2)
    Compiler.globals!(p, state)
    new = applyplan(p, state)
    @test isempty(verify(new))
    @test kind(new.body, 2) === K_CALL && literal(new.body, operand(new.body, 2, 1)) === GlobalRef(Core, :getglobal_partition)
    x = operand(new.body, 3, 2)
    @test isglobal(x) && literal(new.body, x) isa Core.BindingPartition
    @test new.valid_worlds === Compiler.world_range(opt.src)
end

# The global is a constant now. If it gets another value, the code must not run any more: each use needs the edge, whatever
# the row is, also if no row of the body reads a global or calls anything.
@testset "a constant as an operand of $kind" for (kind, text) in Any[
        "return" => "return @box",
        "refine" => "%a = refine @box::Any\n return %a",
        "new" => "%a = new Some{Any}(@box)::Some{Any}\n return %a",
        "splatnew" => "%a = splatnew Some{Any}(@box)::Some{Any}\n return %a",
        "invoke" => "%a = invoke &1 identity(@box)\n return %a",
        "throw_undef_if_not" => "throw_undef_if_not @box :x\n return nothing",
        "gc_preserve_begin" => "%a = gc_preserve_begin (@box)\n gc_preserve_end %a\n return nothing",
        "if" => "if @box {\n exit\n } else {\n exit\n }\n return nothing",
        "exit" => "block {\n exit (@box)\n }\n out %o\n return %o",
        "loop" => "loop (@box) {\n param %a\n exit (%a)\n }\n out %o\n return %o",
        "try, stash" => "try (@box, 1) {\n stash (1: @box)\n exit\n } catch {\n param %e, %a\n exit\n }\n return nothing",
    ]
    text = replace(text, "@box" => string("@", @__MODULE__, ".Globals.box"))
    opt = inferred(calledinstance(Globals.twice, ()))
    empty!(opt.inlining.edges)
    state = PassState(opt)
    ir = parse_ir("func(%f) {\n $text\n}"; objects=Any[calledinstance(identity, (Any,))])
    box = convert(Core.Binding, GlobalRef(Globals, :box))
    named(b, g) = count(literal(b, operand(b, i, k)) === g for i in 1:nrows(b) for k in 1:noperands(b, i) if isglobal(operand(b, i, k)))
    n = named(ir.body, box.globalref)
    p = Plan(ir, state)
    Compiler.globals!(p, state)
    b = applyplan(p, state).body
    @test n > 0 && (named(b, box.globalref), named(b, Base.lookup_binding_partition(Base.get_world_counter(), box))) == (0, n)
    @test opt.inlining.edges == Any[box]
end

@testset "no edge for what nobody needs" begin
    GLOBALS = string("@", @__MODULE__, ".Globals")
    FLAG = "[flag=$(Compiler.IR_FLAGS_REMOVABLE)]"
    "The globals with an edge, if `use` comes after rows that nobody needs, and `change!` changes the plan."
    function edgesof(use, change! = p -> nothing)
        opt = inferred(calledinstance(Globals.twice, ()))
        empty!(opt.inlining.edges)
        state = PassState(opt)
        ir = parse_ir("""
            func(%f) {
              %g = getglobal $GLOBALS.g::Int $FLAG
              %x = new Tuple{Int,Any}(%g, $GLOBALS.box)::Tuple{Int,Any} $FLAG
              %y = refine %x::Tuple{Int,Any} $FLAG
              $use
            }""")
        p = Plan(ir, state)
        change!(p)
        Compiler.globals!(p, state)
        @test isempty(verify(applyplan(p, state)))
        return Set{Symbol}(e.globalref.name for e in opt.inlining.edges)
    end
    all = Set([:g, :box])
    @test isempty(edgesof("return 1"))
    @test edgesof("return %y") == all
    @test edgesof("return %y", p -> UnifiedIR.setoperand!(p, 5, 1, rowval(2))) == Set([:g])
    @test edgesof("return %y", p -> forward!(p, 4, rowval(2))) == Set([:g])
    @test edgesof("%z = call tuple(1)::Any $FLAG\n return %z", p -> UnifiedIR.setoperand!(p, 5, 2,
        UnifiedIR.insertrow!(p, 5, K_CALL, (UnifiedIR.globalval!(p, GlobalRef(Core, :tuple)), rowval(4)), Any, Compiler.IR_FLAGS_REMOVABLE))) == all
    @test edgesof("call println(%y)\n return 1") == all
    @test isempty(edgesof("call println(%y)\n return 1", p -> drop!(p, 5)))
    @test edgesof("loop (1) {\n param %p\n %w = call tuple(%y)::Any $FLAG\n continue (%w)\n }\n unreachable") == all
    # what an extra column names stays too, if that counts as a use
    named(uses) = edgesof("%z = call tuple(1)::Any\n return %z", p -> (addcolumn!(p.ir, Column(:clock, Operand[]; remap=(v, f) -> Operand[f(x) for x in v], uses));
        p.ir.columns[1].values[5] = Operand[rowval(4)]))
    @test isempty(named(false)) && named(true) == all
end

# A column in which no row may stand for one with another value: then the value of the call has to stay.
@testset "a write whose value a column keeps: $keeps" for keeps in (false, true)
    ir = parse_ir("func(%f, %x::Int) {\n %a = call Core.setglobal!(&1, :g, %x)::Int\n %b = call tuple(%a)::Tuple{Int}\n return %b\n}"; objects=Any[Globals])
    addcolumn!(ir, Column(:clock, 0; canreplace=(old, new) -> old === new, derive=identity)).values[3] = Int(keeps)
    state = PassState(inferred(calledinstance(Globals.twice, ())))
    ir.valid_worlds = Compiler.world_range(state.opt.src)
    new = runpass(Compiler.globals!, ir; state)
    @test any(i -> kind(new.body, i) === K_SETGLOBAL, 1:nrows(new.body)) === !keeps
    @test outcome(() -> (Core.setglobal!(Globals, :g, 0); (compile(new)(3), Globals.g))).value === ((3,), 3)
end

@testset "rows that inference seldom makes" begin
    function globalsof(text, objects)
        ir = parse_ir(text; objects)
        state = PassState(inferred(calledinstance(Globals.twice, ())))
        ir.valid_worlds = Compiler.world_range(state.opt.src)
        p = Plan(ir, state)
        Compiler.globals!(p, state)
        new = applyplan(p, state)
        @test isempty(verify(new))
        return new.body
    end
    # nothing is resolved where the world changes
    text = "func(%f) {\n %a = getglobal @(Main.Globals).g\n latestworld\n %b = call tuple(@(Main.Globals).box)\n return %b\n}"
    text = replace(text, "@(Main.Globals)" => string("@", @__MODULE__, ".Globals"))
    b = globalsof(text, Any[])
    @test auxvalue(b, 2) isa GlobalRef && literal(b, operand(b, 4, 2)) isa GlobalRef
    b = globalsof(replace(text, "latestworld" => "nop"), Any[])
    @test auxvalue(b, 2) isa Core.BindingPartition && literal(b, operand(b, nrows(b) - 1, 2)) isa Core.BindingPartition
    # the code of the function stays with the call
    mi = calledinstance(+, (Int, Int))
    b = globalsof("func(%f, %x::Int) {\n %a = invoke_modify &1 modifyglobal!(&2, :g, +, %x)\n return %a\n}", Any[mi, Globals])
    @test kind(b, 3) === K_INVOKE_MODIFY && auxvalue(b, 3) === mi
    @test literal(b, operand(b, 3, 1)) === GlobalRef(Core, :modifyglobal_partition) && noperands(b, 3) == 4 && operand(b, 3, 4) === rowval(2)
    # with a wrong number of arguments it throws, or it is another method that is asked
    for call in ("getglobal(&1)", "getglobal(&1, :g, :monotonic, 1)", "getfield(&1, :g, :monotonic)", "isdefined(&1, :g, :monotonic)",
            "isdefinedglobal(&1, :g, true, :monotonic, 1)", "setglobal!(&1, :g)", "setglobal!(&1, :g, %x, :release, 1)", "swapglobal!(&1, :g)",
            "swapglobal!(&1, :g, %x, :release, 1)", "replaceglobal!(&1, :g, %x)", "replaceglobal!(&1, :g, %x, %x, :release, :monotonic, 1)",
            "modifyglobal!(&1, :g, +)", "modifyglobal!(&1, :g, +, %x, :release, 1)", "setglobalonce!(&1, :g)", "setglobalonce!(&1, :g, %x, :release, :monotonic, 1)")
        b = globalsof("func(%f, %x::Int) {\n %a = call $call\n return %a\n}", Any[Globals])
        @test (call, kind(b, 3)) == (call, K_CALL) && !endswith(string(literal(b, operand(b, 3, 1))), "_partition")
    end
    # the target of a call into C: the body shares it with others, and there is no place for a warning
    ref(m, name) = Expr(:foreigncall, Expr(:tuple, QuoteNode(:jl_cpu_threads), GlobalRef(m, name)), Cint, Core.svec(), 0, QuoteNode(:ccall))
    ex, old = ref(Globals, :lib), ref(Globals.Inner, :oldlib)
    b = globalsof("func(%f) {\n %a = foreigncall &1 ()\n %b = foreigncall &2 ()\n return %a\n}", Any[ex, old])
    @test auxvalue(b, 2).args[1].args[2] isa Core.BindingPartition && auxvalue(b, 2).args[2:end] == ex.args[2:end]
    @test ex == ref(Globals, :lib) && auxvalue(b, 3) === old
end
