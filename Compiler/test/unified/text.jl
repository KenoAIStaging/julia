# This file is a part of Julia. License is MIT: https://julialang.org/license

include("setup.jl")
include("random.jl")
include("parser.jl")

shown(ir::IR) = sprint(show, MIME"text/plain"(), ir)

@testset "written by hand" begin
    # names, defaults, comments, and jumps without a target ...
    ir = parse_ir("""

        func(%f::Core.Const(gcd), %x::Int, %y::Int) {   # "gcd"
          loop ^again (%x, %y) {
            param %p::Int, %q::Int
              %c = call ===(%q, 0)::Bool
            if %c {
              exit ^again (%p)
            } else {
              exit
            }
            %r = call @Base.rem(%p, %q)::Int [flag=0x20 | 0x10]

            continue (%q, %r)
          }
          out %z
          call string("a # {", '"', '(', :(a + b), \$2, (1, "]"))  # {
          return %z
        }
        """)
    # ... are the same as what is printed
    @test difference(ir, parse_ir("""
        func(%1::Core.Const(gcd), %2::Int, %3::Int) {
          loop ^4 (%2, %3) {
            param %5::Int, %6::Int
            %7 = call ===(%6, 0)::Bool
            if ^8 %7 {
              exit ^4 (%5)
            } else {
              exit ^8
            }
            %11 = call @Base.rem(%5, %6)::Int  [flag=0x30]
            continue ^4 (%6, %11)
          }
          out %13::Any
          %14 = call string("a # {", '"', '(', :(a + b), \$2, (1, "]"))::Any
          return %13
        }
        """; exact=true)) === nothing
    @test literal(ir.body, operand(ir.body, 14, 2)) == "a # {" && operand(ir.body, 14, 6) === sparamval(2)
    @test rowtype(ir, 13) === Any && rowtype(ir, 1) === Core.Const(gcd) && isempty(ir.columns)
    # numbers are only names
    @test difference(parse_ir("func(%7) {\n return %7\n}"), parse_ir("func(%x) {\n return %x\n}")) === nothing

    # every construct that the other bodies do not have
    objects = Any[Base.method_instance(gcd, (Int, Int)), :descriptor]
    text = """
        func(%c::Bool, %n::Int) unordered {
          %d = ext :delay(%o, \$1)::Union{} [clock=%c]   # names a later row
          if ^cond %c unordered {
            exit (%d)
          } else {
            exit ^cond (undef)
          }
          out %o [flag=0x1]
          throw_undef_if_not %c :x::Union{}
          ext ^e :closure (%n) {
            param %self
            return %n
          } also {
            return %n
          }
          out %p::Int, %q
          ext :empty()
          block {
            call gcd(%n, @Main.x, \$3)::Int
            invoke &1 gcd(%n, %n)::Int
            invoke_modify &1 modifyfield!(%n, :x, +, 1)
            new Base.RefValue{Int}(%n)::Base.RefValue{Int}
            splatnew Tuple{Int}(%n)
            foreigncall &2 (%n, %n)
            foreigncall &2 ()
            cfunction &2 ()
            new_opaque_closure (Tuple{}, Int, Int, true, nothing)
            refine %n::Int8
            getglobal @Main.x
            getglobal @Base.:+
            setglobal @Main.x %n
            sparam 2
            sparam_isdefined 2
            copyast QuoteNode(:x)
            foreignglobal :environ ()
            foreignglobal &2 (%n)
            expr Expr(:global, :x) ()
            expr Expr(:global, :y) (%n, %c)
            boundscheck off
            boundscheck on
            boundscheck inherited
            %t = gc_preserve_begin (%n)
            gc_preserve_end %t
            aliasscope_begin
            aliasscope_end
            coverage
            latestworld
            nop
            loop ^l {
              loopinfo Expr(:loopinfo, Symbol("llvm.loop.isvectorized"))
              continue ^l.2 (undef)
            } also {
              param %v
              try ^t (undef, %n) {
                stash ^t (keep)
                stash (undef)
                exit
              } catch unordered {
                param %e, %s
                exit ^t
              }
              try (%n) {
                continue ^l.1
              }
              unreachable
            }
            unreachable
          }
          return %o
        }
        """
    clock = Column(:clock, nothing)
    ir = parse_ir(text; objects, columns=[clock])
    @test isempty(setdiff([Kind(UInt8(i)) for i in eachindex(KINDS)], [kind(ir.body, i) for i in 1:nrows(ir.body)]))
    @test isunordered(ir.body, 1) && [isunordered(ir.body, r) for r in regions(ir.body, 4)] == [true, false]
    @test column(ir, :clock).values[3] === rowval(1) && operand(ir.body, 3, 1) === rowval(7)
    # The text for people: what it cannot say is known in this body.
    text = replace(shown(ir), "MethodInstance for gcd(::Int$(Sys.WORD_SIZE), ::Int$(Sys.WORD_SIZE))" => "&1", ":descriptor" => "&2")
    @test difference(ir, parse_ir(text; objects, columns=[clock], exact=true)) === nothing
    text, objects = exact_text(ir)
    @test difference(ir, parse_ir(text; objects, columns=[clock], exact=true)) === nothing

    # what `check` is for
    text = "func(%x) {\n return undef\n}"
    @test_throws "not a valid body" parse_ir(text)
    @test [p.row for p in verify(parse_ir(text; check=false))] == [2]
    @test nrows(parse_ir(shown(IR())).body) == 0
end

@testset "literals keep their type" begin
    for x in Any[1, -10, Int32(1), Int8(-1), Int128(2), 0x01, 1.0, 1.0f0, Float16(1), -0.0, NaN, typemin(Int), true, nothing, missing,
                 'a', '\'', '"', '\\', "a\"b\\", "}{ (# %1", :x, :+, Symbol("a b"), :(a.b), QuoteNode(:x), QuoteNode(QuoteNode(1)),
                 GlobalRef(Base, :sin), GlobalRef(Base, :+), Int, Vector{Int}, Union{}, Union{Int,Nothing}, (1, 2.5), Any[], sin, ===, +, !,
                 Core.Const(1), Base]
        ir = body((b, c, n) -> emit!(b, K_RETURN, emit!(b, K_CALL, literalval!(b, x), literalval!(b, x); type = x isa Type ? x : Any)))
        new = parse_ir(shown(ir))
        ok = x isa Expr ? literal(new.body, operand(new.body, 3, 1)) == x : difference(ir, new) === nothing
        ok || println(shown(ir))
        @test ok
    end
end

@testset "bodies that differ" begin
    ir(row) = parse_ir("func(%x) {\n %y = $row\n return %y\n}")
    for (a, b) in ("refine 1" => "refine 1.0", "refine 1" => "refine Int8(1)", "refine 0.0" => "refine -0.0", "refine :a" => "refine :b",
                   "getglobal @Base.a" => "getglobal @Base.b", "getglobal @Base.a" => "getglobal @Core.a", "sparam 1" => "sparam 2",
                   "refine %x" => "refine 1", "call tuple(%x)" => "call tuple(%x, %x)", "refine %x" => "copyast %x", "refine %x::Int" => "refine %x::Any")
        @test difference(ir(a), ir(b)) isa String
        @test difference(ir(a), ir(a)) === nothing
    end
end

@testset "errors say where and what" begin
    for (row, line, message) in (("%a = call +(%b)", 2, "nothing has the name `b`"), ("%a = cal +(%x)", 2, "no kind `cal`"), ("exit", 2, "no operation around it"),
                                 ("call +", 2, "expected `(...)`"), ("return", 2, "needs an operand"), ("nop\n%x = refine %x", 3, "name of two rows"),
                                 ("if %x\n}", 2, "with or without regions"), ("nop {\n}", 2, "with or without regions"), ("block {\nexit\n} else {\n}", 4, "not the word"),
                                 ("call +(\"", 2, "a quote is not closed"), ("call +)", 2, "a bracket is closed"), ("%a = nop", 2, "has no value"),
                                 ("nop [flg=1]", 2, "no column `flg`"), ("block {", 0, "the text ends before"), ("}\nnop", 3, "text after the end"),
                                 ("refine a b", 2, "is not Julia code"), ("getglobal x", 2, "is not a global"), ("boundscheck maybe", 2, "expected `off`"),
                                 ("loop ^l {\ncontinue ^l.2\n}", 3, "no such region"), ("param x", 2, "is not a name"),
                                 # what is missing is not `nothing`
                                 ("call +(%x,,%x)", 2, "a value is missing"), ("call (%x)", 2, "a value is missing"), ("new (%x)", 2, "a value is missing"),
                                 ("setglobal @x", 2, "a value is missing"), ("throw_undef_if_not %x", 2, "a value is missing"),
                                 ("foreigncall (%x)", 2, "a value is missing"), ("nop [flag=]", 2, "a value is missing"), ("call +(%x)::", 2, "a type is missing"),
                                 ("call +(%x)::5", 2, "is not a type"), ("call +(%x)::NoSuchType", 2, "`NoSuchType` throws"), ("nop [flag=1, flag=2]", 2, "`flag` twice"),
                                 ("nop [flag=-1]", 2, "is not a flag"), ("nop [loc=(1, 2)]", 2, "is not a location"), ("copyast &1", 2, "there is no object `&1`"),
                                 ("getglobal @NoSuchModule.x", 2, "`NoSuchModule` throws"), ("getglobal @(1).x", 2, "is not a module"))
        e = try parse_ir("func(%x) {\n$row\n}\n"); nothing catch e; e end
        @test e isa TextError && e.line == line && occursin(message, e.message)
    end
    @test_throws "expected `func(...) {`" parse_ir("function(%x) {\n}")
    # with `exact`, numbers have to be right
    @test_throws "row 1 has the number 2" parse_ir("func(%2) {\n return %2\n}"; exact=true)
end

@testset "any body, forth and back" begin
    nbodies = 0
    for seed in 1:400
        rng = Xoshiro(seed)
        ir = randombody(rng, rand(rng, 3:30); marks = seed > 100)
        addcolumn!(ir, Column(:clock, 0))
        for i in 1:nrows(ir.body)
            rand(rng) < 0.2 && settype!(ir, i, rand(rng, Any[Int, Any, Union{}, Vector{Any}, Core.Const("a")]))
            rand(rng) < 0.1 && setinfo!(ir, i, rand(rng, Any[:info, "::Any  [flag=0x1]"]))
            rand(rng) < 0.1 && setflag!(ir, i, rand(rng, UInt32))
            rand(rng) < 0.1 && (ir.columns[1].values[i] = rand(rng, Any["x", rowval(1), 1, nothing]))
            rand(rng) < 0.1 && (s = ir.body.stmts[i]; ir.body.stmts[i] = Stmt(s.kind, s.region, s.offset, s.noperands, s.aux, (Int32(1), Int32(-2), Int32(i))))
        end
        columns = [Column(:clock, 0)]
        text, objects = exact_text(ir)
        new = parse_ir(text; objects, columns, exact=true)
        @test difference(ir, new) === nothing
        @test exact_text(new) == (text, objects)
        # `difference` sees one change of each sort
        i = rand(rng, 1:nrows(ir.body))
        for change! in (x -> settype!(x, i, Pair), x -> setinfo!(x, i, :other), x -> setflag!(x, i, ~rowflag(x, i)), x -> (x.columns[1].values[i] = :other),
                        x -> (x.body.regions[1] = Region(0, 0, 1, nrows(x.body), 9)), x -> (x.body.stmts[i] = Stmt(Kind(0x01), 1, 0, 99, 0, NOLOC)),
                        x -> isempty(x.body.operands) || (k = rand(rng, eachindex(x.body.operands)); x.body.operands[k] = Operand(0x00ffffff)))
            other = copy(ir)
            change!(other)
            isempty(ir.body.operands) || @test difference(ir, other) !== nothing
        end
        nbodies += nrows(ir.body) > 10
    end
    @test nbodies > 200
end
