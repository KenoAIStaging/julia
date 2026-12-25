# This file is a part of Julia. License is MIT: https://julialang.org/license

# What optimized code shows of the effects of a function, what it costs to inline it, and what is stored.

include("effectslib.jl")

"""
The text with flags: a call of `secret` or `secretcondition` is not consistent, one of `secretfail` may throw too, one of `note`
has an effect, `fail`, `throwsif` and an `if` whose condition may be no `Bool` may throw. All else has all.
"""
function flagged(text::String)
    ir = parse_ir(text)
    b = ir.body
    for i in 1:nrows(b)
        f = kind(b, i) === K_CALL ? literal(b, operand(b, i, 1)) : nothing
        setflag!(ir, i, f === secret || f === secretcondition ? ALLFLAGS & ~IR_FLAG_CONSISTENT : f === secretfail ? ALLFLAGS & ~(IR_FLAG_CONSISTENT | IR_FLAG_NOTHROW) :
            f === note ? ALLFLAGS & ~IR_FLAG_EFFECT_FREE :
            f === fail || f === throwsif || kind(b, i) === K_IF && rowtype_(ir, operand(b, i, 1)) !== Bool ?
            ALLFLAGS & ~IR_FLAG_NOTHROW : ALLFLAGS)
    end
    return ir
end

# `true`: consistent. `false`: not, and running it shows it. `nothing`: not known, but it is.
function checkconsistent(what, text::String; today=true)
    ir = flagged(text)
    does = any(x -> varies(ir, Any[nothing, x, 2], 60), 0:4)
    says = is_consistent(shows(ir))
    @testset "$what" begin
        @test says === (what in KNOWS)
        @test !(says && does)
        @test does === !(what in KNOWS || what in COULDKNOW)
        today && @test is_consistent(shows(export_ircode(ir))) === says
    end
end
const KNOWS = ["not used", "a call before the ways meet", "ways meet early", "ways meet in the next round", "one way leaves the loop", "inner if", "ways to two more regions"]
const COULDKNOW = ["same returned", "same joined"]

@testset "consistent" begin
    program(s) = "func(%f, %x::Int, %y::Int) {\n %s = call secret(%x)::Int\n %c = call >(%s, 64)::Bool\n $s\n }"
    checkconsistent("not used", program("%z = call pure(%s)::Int\n return %x"))
    checkconsistent("not used, but throws", "func(%f, %x::Int, %y::Int) {\n %s = call secretfail(%x)::Int\n return %x\n }")
    checkconsistent("returned", program("%z = call pure(%s)::Int\n return %z"))
    checkconsistent("may throw", program("%z = call throwsif(%s)::Int\n return 1"))
    checkconsistent("joined", program("if ^i %c {\n exit (1)\n } else {\n exit (2)\n }\n out %o::Int\n return %o"))
    checkconsistent("same joined", program("if ^i %c {\n exit (1)\n } else {\n exit (1)\n }\n out %o::Int\n return %o"); today=false) # not two ways in the export
    checkconsistent("two returns", program("if ^i %c {\n return 1\n } else {\n exit\n }\n return 2"))
    checkconsistent("same returned", program("if ^i %c {\n return 1\n } else {\n exit\n }\n return 1"))
    checkconsistent("one way throws", program("if ^i %c {\n %z = call throwsif(3)::Int\n exit\n } else {\n exit\n }\n return 1"))
    checkconsistent("a call before the ways meet", program("if ^i %c {\n %z = call pure(3)::Int\n exit\n } else {\n exit\n }\n %w = call throwsif(%x)::Int\n return %w"))
    # The ways meet behind the inner `if`: what is returned behind the outer one does not depend on it.
    checkconsistent("ways meet early", program("if ^o true {\n if ^i %c {\n exit\n } else {\n exit\n }\n exit ^o (%x)\n } else {\n exit ^o (1)\n }\n out %o::Int\n return %o"))
    # One way leaves the block, the other goes through what is behind the `if`.
    checkconsistent("behind the if", program("block ^b {\n if ^i %c {\n exit ^b (1)\n } else {\n exit ^i\n }\n exit ^b (2)\n }\n out %o::Int\n return %o"))
    checkconsistent("throws behind the if", program("block ^b {\n if ^i %c {\n exit ^b\n } else {\n exit ^i\n }\n %w = call throwsif(3)::Int\n exit ^b\n }\n return 1"))
    checkconsistent("returns behind the if", program("block ^b {\n if ^i %c {\n exit ^b\n } else {\n exit ^i\n }\n return 2\n }\n return 1"))
    checkconsistent("inner if", program("if ^o %c {\n if ^i %c {\n exit ^i (1)\n } else {\n exit ^i (2)\n }\n out %p::Int\n exit ^o\n } else {\n exit ^o\n }\n return %x"))
    checkconsistent("ways meet in the next round", program("""
        loop ^l (0, %x) {
            param %i::Int
            param %a::Int
            %t = call >(%i, 3)::Bool
            %n = call +(%i, 1)::Int
            if ^e %t {
                exit ^l (%a)
            } else {
                exit ^e
            }
            if ^i %c {
                exit ^i
            } else {
                exit ^i
            }
            %m = call pure(%a)::Int
            continue ^l (%n, %m)
        }
        out %o::Int
        return %o"""))
    checkconsistent("next round differs", """
        func(%f, %x::Int, %y::Int) {
            loop ^l (0, %x) {
                param %i::Int
                param %a::Int
                %t = call >(%i, 2)::Bool
                %n = call +(%i, 1)::Int
                if ^e %t {
                    exit ^l (%a)
                } else {
                    exit ^e
                }
                %s = call secret(%i)::Int
                %c = call >(%s, 64)::Bool
                if ^i %c {
                    continue ^l (%n, 1)
                } else {
                    continue ^l (%n, 2)
                }
                unreachable
            }
            out %o::Int
            return %o
        }""")
    checkconsistent("a round more throws", """
        func(%f, %x::Int, %y::Int) {
            loop ^l (1) {
                param %i::Int
                %n = call +(%i, 1)::Int
                %w = call throwsif(%i)::Int
                %s = call secret(%i)::Int
                %c = call >(%s, 64)::Bool
                if ^i %c {
                    exit ^l
                } else {
                    continue ^l (%n)
                }
                unreachable
            }
            return %x
        }"""; today=false) # wrong
    # The number of rounds is not the same, so what the last one gives is not.
    checkconsistent("rounds", """
        func(%f, %x::Int, %y::Int) {
            loop ^l (0) {
                param %i::Int
                %n = call +(%i, 1)::Int
                %s = call secret(%i)::Int
                %c = call >(%s, 65)::Bool
                if ^i %c {
                    exit ^l (%i)
                } else {
                    continue ^l (%n)
                }
                unreachable
            }
            out %o::Int
            return %o
        }""")
    checkconsistent("one way leaves the loop", """
        func(%f, %x::Int, %y::Int) {
            loop ^l (0) {
                param %i::Int
                %n = call +(%i, 1)::Int
                %s = call secret(%i)::Int
                %c = call >(%s, 65)::Bool
                if ^i %c {
                    exit ^l
                } else {
                    continue ^l (%n)
                }
                unreachable
            }
            return %x
        }""")
    # A value of one round is used in a later one. Today's analysis is wrong for these three.
    later(use) = """
        func(%f, %x::Int, %y::Int) {
            loop ^l (0, 0, 0) {
                param %i::Int
                param %a::Int
                param %b::Int
                %n = call +(%i, 1)::Int
                %t = call >(%i, 3)::Bool
                if ^e %t {
                    exit ^l (%b)
                } else {
                    exit ^e
                }
                $use
                %s = call secret(%i)::Int
                continue ^l (%n, %s, %a)
            }
            out %o::Int
            return $(isempty(use) ? "%o" : 3)
        }"""
    checkconsistent("later round", later(""); today=false)
    checkconsistent("later round returns", later("%c = call >(%a, 64)::Bool\n if ^i %c {\n return 2\n } else {\n exit ^i\n }"); today=false)
    checkconsistent("later round throws", later("%c = call >(%a, 64)::Bool\n if ^i %c {\n %w = call fail(1)::Union{}\n unreachable\n } else {\n exit ^i\n }"); today=false)
    # The region where one way goes and what follows there: from the second region the loop is left with another value.
    checkconsistent("regions", program("""
        loop ^l (0) {
            param %i::Int
            if ^i %c {
                continue ^l.2 (%i)
            } else {
                exit ^l (5)
            }
            unreachable
        } also {
            param %j::Int
            exit ^l (%j)
        }
        out %o::Int
        return %o"""))
    # All that is fed to a place where ways meet may differ, not only what stands first.
    checkconsistent("second out", program("if ^i %c {\n exit (1, 1)\n } else {\n exit (1, 2)\n }\n out %o::Int\n out %q::Int\n return %q"))
    checkconsistent("second parameter of a region", program("""
        loop ^l {
            if ^i %c {
                continue ^l.2 (1, 1)
            } else {
                continue ^l.2 (1, 2)
            }
            unreachable
        } also {
            param %i::Int
            param %j::Int
            exit ^l (%j)
        }
        out %o::Int
        return %o"""))
    # What a loop starts with.
    checkconsistent("start of a loop", program("""
        loop ^l (%s) {
            param %i::Int
            %d = call >(%i, 0)::Bool
            if ^e true {
                exit ^l (%i)
            } else {
                exit ^e
            }
            continue ^l (%i)
        }
        out %o::Int
        return %o"""))
    # The ways go to two regions of the loop and meet behind it.
    tworegions(last) = program("""
        loop ^l {
            if ^i %c {
                continue ^l.2
            } else {
                continue ^l.3
            }
            unreachable
        } also {
            exit ^l
        } also {
            %w = call $last(3)::Int
            exit ^l
        }
        return 1""")
    checkconsistent("ways to two more regions", tworegions("pure"))
    checkconsistent("ways to two more regions, one throws", tworegions("throwsif"))
    # How often the inner loop runs differs, and so what the next round of the outer one gets.
    checkconsistent("rounds of an inner loop", """
        func(%f, %x::Int, %y::Int) {
            loop ^o (0, 0) {
                param %i::Int
                param %a::Int
                %t = call >(%i, 2)::Bool
                if ^e %t {
                    exit ^o (%a)
                } else {
                    exit ^e
                }
                %n = call +(%i, 1)::Int
                loop ^l (0) {
                    param %j::Int
                    %m = call +(%j, 1)::Int
                    %s = call secret(%j)::Int
                    %c = call >(%s, 34)::Bool
                    if ^k %c {
                        continue ^o (%n, %j)
                    } else {
                        exit ^k
                    }
                    continue ^l (%m)
                }
                unreachable
            }
            out %r::Int
            return %r
        }""")
    checkconsistent("condition that may be no Bool", "func(%f, %x::Int, %y::Int) {\n %s = call secretcondition(%x)::Any\n if ^i %s {\n exit\n } else {\n exit\n }\n return 1\n }")
    # Only the operand that says whether to check the bounds may differ, and not the index.
    for (what, index, says) in (("index", "%s", false), ("boundscheck", "%x", true))
        ir = flagged("func(%f, %x::Int, %t::Tuple{Int,Int}) {\n %s = call secret(%x)::Int\n %b = boundscheck inherited::Bool\n %v = call getfield(%t, $index, %b)::Int\n return %v\n }")
        b = ir.body
        i = findfirst(i -> kind(b, i) === K_BOUNDSCHECK, 1:nrows(b))
        setflag!(ir, i, ALLFLAGS & ~IR_FLAG_CONSISTENT)
        @testset "$what of getfield" begin
            @test is_consistent(shows(ir)) === is_consistent(shows(export_ircode(ir))) === says
        end
    end
end

# As many places to go to as branches. If each branch passes the rows of all others again, this takes seconds and not milliseconds.
@testset "many branches" begin
    n = 2000
    for own in (true, false) # each branch with a condition of its own, or all with the same
        text = IOBuffer()
        println(text, "func(%f, %x::Int) {\n %c = call secretcondition(%x)::Bool")
        foreach(k -> println(text, "block ^b$k {"), n:-1:1)
        for k in 1:n
            own && println(text, "%c$k = call secretcondition(%x)::Bool")
            println(text, "if ^i$k %c$(own ? k : "") {\n exit ^b$k\n } else {\n exit\n }")
        end
        foreach(k -> println(text, "exit ^b$k\n }\n %z$k = call pure($k)::Int"), 1:n)
        ir = flagged(String(take!(text)) * "return 1\n }")
        @test is_consistent(shows(ir))
        @test minimum(@elapsed(shows(ir)) for _ in 1:3) < 0.3
    end
end

@testset "random programs" begin
    n = randomconsistent(1:3000)
    @test n.consistent > 50
    @test n.todaymore == 0
end

@testset "an if with a marked condition in a function that may not end" begin
    ir = flagged("func(%f, %x::Int) {\n %s = call secret(%x)::Bool\n if ^i %s {\n exit\n } else {\n exit\n }\n return 1\n }")
    @test is_consistent(shows(ir)) && !is_consistent(shows(ir, EFFECTS_UNKNOWN))
end

mutable struct Counted; n::Int; end
mutable struct Holder; c::Counted; end
module Finish
    import ..Counted, ..Holder
    localobject(x::Int) = (r = Ref(x); r[] += 1; r[])
    @noinline store!(c, x) = (c.n = x; nothing)
    calleewrites(x::Int) = (c = Counted(x); store!(c, x + 1); c.n)
    returned(x::Int) = (c = Counted(x); store!(c, x + 1); c)
    oneoftwo(x::Int) = (c = x > 1 ? Counted(x) : Counted(3); store!(c, x + 1); 1)
    condition(x) = x ? 1 : 2
    foreign(x::Cint) = ccall(:abs, Cint, (Cint,), x)
    argument(c::Counted, x::Int) = store!(c, x)
    returnsargument(c::Counted, x::Int) = (store!(c, x); c)
    returnsfirst(c::Counted, d::Counted, x::Int) = (store!(c, x); store!(d, x); c)
    returnssecond(c::Counted, d::Counted, x::Int) = (store!(c, x); store!(d, x); d)
    keepsargument(h::Holder, c::Counted, x::Int) = (h.c = c; store!(c, x))
    keepslater(h::Holder, c::Counted, x::Int) = (store!(c, x); h.c = c; nothing)
    # What stands first decides. (Escape analysis takes objects that get the same value for one, so these get constants.)
    @noinline reset!(c::Counted, d::Counted) = (c.n = 0; d.n = 1; nothing)
    @noinline reset!(h::Holder, d::Counted) = (h.c.n = 0; d.n = 1; nothing)
    @noinline reset!(d::Counted, h::Holder) = (h.c.n = 0; d.n = 1; nothing)
    storesin(c::Counted, x::Int) = (e = Counted(x); reset!(c, e); e)
    storesinlater(c::Counted, x::Int) = (e = Counted(x); reset!(e, c); e)
    storesfrom(c::Counted, x::Int) = (e = Holder(c); f = Counted(x); reset!(e, f); f)
    storesfromlater(c::Counted, x::Int) = (e = Holder(c); f = Counted(x); reset!(f, e); f)
    storestwice(c::Counted, x::Int) = (e = Counted(x); reset!(c, c); reset!(e, e); e)
    storestwicelater(c::Counted, x::Int) = (e = Counted(x); reset!(e, e); reset!(c, c); e)
    # Escape analysis has looked at the first, because it gives an object of its own to a callee. It returns one that others know.
    @noinline kept(x::Int) = (c = Counted(0); store!(c, 1); x > 1 ? KEPT : OTHER)
    writeskept(x::Int) = store!(kept(x), x)
    # What this one returns is new, or what it is given.
    @noinline made(x::Int) = Counted(x)
    writesmade(x::Int) = store!(made(x), x)
    @noinline either(c::Counted, d::Counted, x::Int) = x > 1 ? c : d
    writeseither(x::Int) = store!(either(Counted(x), made(x), x), x)
    writesgiven(c::Counted, x::Int) = store!(either(c, made(x), x), x)
    writesgivenkept(x::Int) = store!(either(kept(x), made(x), x), x)
    @noinline scoped() = Core.current_scope()::Counted
    writesscoped(x::Int) = store!(scoped(), x)
    @noinline putin!(h::Holder, c::Counted) = (h.c = c; nothing)
    @noinline writesin!(h::Holder) = (h.c.n = 7; nothing)
    writesputin(x::Int) = (h = Holder(Counted(1)); putin!(h, kept(x)); writesin!(h))
    writesnew(x::Int) = (h = Holder(Counted(x)); writesin!(h))
    callskept(x::Int) = (writeskept(x); nothing)
    callsputin(x::Int) = (writesputin(x); nothing)
    callsgivenkept(x::Int) = (writesgivenkept(x); nothing)
    const OTHER = Counted(1)
    const KEPT = Counted(1)
    # In the first round this is an object that others see, in the next ones it is not. It is a parameter of the loop, not an argument.
    firstkept(x::Int) = (c = KEPT; i = 0; while i < x; store!(c, i); i += 1; c = Counted(i); end; nothing)
    madeineachround(x::Int) = (c = Counted(x); i = 0; while i < x; store!(c, i); i += 1; c = Counted(i); end; nothing)
    globalobject(x::Int) = store!(KEPT, x)
    # The write itself is in the body, and is no `setfield!`.
    writesmemory(v::Memory{Int}) = (@inbounds v[1] = 2; nothing)
    writesmemoryat(v::Memory{Int}, i::Int) = (v[i] = 2; nothing)
    picked(t::NTuple{3,Int}, i::Int) = t[i]
    indexed(v::Vector{Int}, i::Int) = v[i]
    inboundsindexed(v::Vector{Int}, i::Int) = @inbounds v[i]
    knowncondition(x::Int) = sizeof(x) == 8 ? x : error("no")
    maythrow(x::Int) = x > 3 ? throw("big") : x
    dynamic(x::Vector{Any}) = length(string(x[1]))
    summed(v::Vector{Int}) = (s = 0; for x in v; x < 0 && continue; x == 5 && continue; s += x; end; s)
    infinite(p::Ptr{Int}) = while true; unsafe_store!(p, 1); end
    caught(x::Vector{Int}) = try; x[1]; catch; 0; end
    @inline smaller(x::Float64, y::Float64) = ifelse(x < y, sqrt(x), y * 2.0)
end
const FUNCTIONS = Any[(Finish.localobject, (Int,)), (Finish.calleewrites, (Int,)), (Finish.argument, (Counted, Int)),
    (Finish.returned, (Int,)), (Finish.oneoftwo, (Int,)), (Finish.condition, (Any,)), (Finish.foreign, (Cint,)),
    (Finish.globalobject, (Int,)), (Finish.picked, (NTuple{3,Int}, Int)), (Finish.indexed, (Vector{Int}, Int)), (Finish.inboundsindexed, (Vector{Int}, Int)),
    (Finish.knowncondition, (Int,)), (Finish.maythrow, (Int,)), (Finish.dynamic, (Vector{Any},)), (Finish.summed, (Vector{Int},)),
    (Finish.infinite, (Ptr{Int},)), (Finish.caught, (Vector{Int},)), (Finish.smaller, (Float64, Float64)),
    (Finish.returnsargument, (Counted, Int)), (Finish.returnsfirst, (Counted, Counted, Int)), (Finish.returnssecond, (Counted, Counted, Int)),
    (Finish.keepsargument, (Holder, Counted, Int)), (Finish.keepslater, (Holder, Counted, Int)), (Finish.firstkept, (Int,)), (Finish.madeineachround, (Int,)),
    (Finish.storesin, (Counted, Int)), (Finish.storesinlater, (Counted, Int)),
    (Finish.storesfrom, (Counted, Int)), (Finish.storesfromlater, (Counted, Int)),
    (Finish.storestwice, (Counted, Int)), (Finish.storestwicelater, (Counted, Int)),
    (Finish.writesmemory, (Memory{Int},)), (Finish.writesmemoryat, (Memory{Int}, Int)),
    (Base.push!, (Vector{Int}, Int)), (Base.sort!, (Vector{Int},)), (Base.hash, (String, UInt)), (Base.parse, (Type{Int}, String))]

@testset "the other effects" begin
    for (f, types) in FUNCTIONS
        ir = optimized(f, types)
        @testset "$f" begin
            for before in (TERMINATES, EFFECTS_UNKNOWN)
                new, old = shows(ir, before), shows(export_ircode(ir), before)
                if f in (Finish.returnssecond, Finish.keepslater)
                    # On rows, two arguments that get the same number are not one object. And a cache that was made from
                    # `IRCode` does not say whether the callee stored something of others: then an argument counts as escaping.
                    @test Effects(new; effect_free=old.effect_free) === old && !is_effect_free(new)
                else
                    @test new === old
                end
            end
        end
    end
    effects(f, types) = shows(optimized(f, types))
    @test is_effect_free(effects(Finish.calleewrites, (Int,)))
    @test effects(Finish.argument, (Counted, Int)).effect_free === EFFECT_FREE_IF_INACCESSIBLEMEMONLY
    @test effects(Finish.globalobject, (Int,)).effect_free === ALWAYS_FALSE
    @test effects(Finish.returnsargument, (Counted, Int)).effect_free === ALWAYS_FALSE
    @test effects(Finish.writesmemory, (Memory{Int},)).effect_free === effects(Finish.writesmemoryat, (Memory{Int}, Int)).effect_free === ALWAYS_FALSE
    @test effects(Finish.firstkept, (Int,)).effect_free === ALWAYS_FALSE
    for f in (Finish.storesin, Finish.storesfrom, Finish.storestwice)
        @test effects(f, (Counted, Int)).effect_free === EFFECT_FREE_IF_INACCESSIBLEMEMONLY
    end
    for f in (Finish.storesinlater, Finish.storesfromlater, Finish.storestwicelater)
        @test effects(f, (Counted, Int)).effect_free === ALWAYS_FALSE
    end
    @test is_effect_free(effects(Finish.writesnew, (Int,)))
    for f in (Finish.writesmade, Finish.writeseither)
        # The passes on `IRCode` store less about the callee: not that its result is a new object.
        @test is_effect_free(effects(f, (Int,))) broken=!Compiler.unified_enabled()
    end
    @test !is_effect_free(effects(Finish.writesgiven, (Counted, Int)))
    @test !is_effect_free(effects(Finish.writesscoped, (Int,)))
    for (f, caller) in ((Finish.writeskept, Finish.callskept), (Finish.writesputin, Finish.callsputin),
                        (Finish.writesgivenkept, Finish.callsgivenkept))
        @test effects(f, (Int,)).effect_free === ALWAYS_FALSE
        # The caller as this compiler makes it. The analysis on `IRCode` finds no effect in a function that writes to an
        # object which a callee returns from a global, so the passes on `IRCode` lose the call: a wrong result.
        ir = only(Base.code_ircode(caller, (Int,); interp=NativeInterpreter()))[1]
        ir.argtypes[1] = Tuple{}
        @test (Finish.KEPT.n = 1; Core.OpaqueClosure(ir)(7); Finish.KEPT.n == 7) broken=!Compiler.unified_enabled()
    end
    @test (Finish.firstkept(1); Finish.KEPT.n == 0)
    @test effects(Finish.picked, (NTuple{3,Int}, Int)).noub === NOUB_IF_NOINBOUNDS
    @test effects(Finish.inboundsindexed, (Vector{Int}, Int)).noub === ALWAYS_FALSE
    @test effects(Finish.knowncondition, (Int,)).nothrow && !effects(Finish.maythrow, (Int,)).nothrow
    @test effects(Finish.localobject, (Int,)).nortcall && !effects(Finish.dynamic, (Vector{Any},)).nortcall
    @test effects(Finish.returned, (Int,)).effect_free === effects(Finish.oneoftwo, (Int,)).effect_free === ALWAYS_FALSE
    @test !effects(Finish.condition, (Any,)).nothrow
    # Only a call can ask inference for a type.
    ir = flagged("func(%f, %x::Int) {\n %y = call pure(%x)::Int\n %z = new @Main.Counted(%y)::Counted\n return %y\n }")
    asks(i) = (new = copy(ir); setflag!(new, i, ALLFLAGS & ~IR_FLAG_NORTCALL); !shows(new).nortcall)
    @test asks(3) && !asks(4)
    # A `modifyglobal!` does call the function that it is given.
    modifies(object) = shows(allflags(parse_ir("func(%f, %x::Int) {\n %a = invoke_modify &1 modifyglobal!(&2, :KEPT, +, %x)\n return %x\n }";
        objects=Any[object, Finish]); but=IR_FLAG_NORTCALL)).nortcall
    codeof(f, types) = (precompile(f, types); calledinstance(f, types).cache)
    @test modifies(codeof(Finish.localobject, (Int,)))
    @test !modifies(codeof(Finish.dynamic, (Vector{Any},)))
    @test !modifies(calledinstance(Finish.localobject, (Int,)))
    # What inference proved stays proved, also where the body only shows it for a call without `@inbounds`.
    @test is_noub(shows(optimized(Finish.picked, (NTuple{3,Int}, Int)), Effects(TERMINATES; noub=ALWAYS_TRUE)))
    # There is no undefined behavior without `@inbounds` if the last operand is a `boundscheck` that is not off. Another `Bool` is none.
    for (check, noub) in (("boundscheck inherited", NOUB_IF_NOINBOUNDS), ("boundscheck on", NOUB_IF_NOINBOUNDS),
                          ("boundscheck off", ALWAYS_FALSE), ("call >(%i, 3)", ALWAYS_FALSE))
        ir = allflags(parse_ir("func(%f, %t::Tuple{Int,Int}, %i::Int) {\n %b = $check::Bool\n %v = call getfield(%t, %i, %b)::Int\n return %v\n }"))
        setflag!(ir, 5, ALLFLAGS & ~(IR_FLAG_NOUB | IR_FLAG_NOTHROW))
        @test shows(ir).noub === shows(export_ircode(ir)).noub === noub
    end
    # What escape analysis found is kept for callers.
    # (Asked for the first argument: the second is a number, of which rows say nothing. And rows have a bit more.)
    for (f, types) in ((Finish.calleewrites, (Int,)), (Finish.argument, (Counted, Int)), (Finish.returnsargument, (Counted, Int)))
        ir = optimized(f, types)
        new, old = analyzed(ir).analysis_results.result, analyzed(export_ircode(ir)).analysis_results.result
        @test new isa Compiler.EscapeAnalysis.ArgEscapeCache && new.argescapes[2].escape_bits & 0x07 == old.argescapes[2].escape_bits
    end
    # Nothing is said of a body with an unordered region or with an operation of a package.
    region(mark) = "func(%f, %x::Int, %c::Bool) {\n if ^i %c $mark {\n exit\n } else {\n exit\n }\n return %x\n }"
    package = "func(%f, %x::Int) {\n ext ^e :closure (%x) {\n return 1\n }\n return %x\n }"
    @test shows(allflags(parse_ir(region("")))) !== TERMINATES
    @test shows(allflags(parse_ir(region("unordered")))) === TERMINATES
    @test shows(allflags(parse_ir(package))) === TERMINATES
    @test shows(allflags(parse_ir("func(%f, %x::Int) {\n %y = ext :none(%x)::Int\n return %x\n }"))) === TERMINATES
end

@testset "cost" begin
    params = Compiler.OptimizationParams()
    cost(ir, threshold=1000) = Int(Compiler.inline_cost_model(ir, params, threshold))
    for (f, types) in FUNCTIONS
        ir = optimized(f, types)
        code = export_ircode(ir)
        back = count(i -> kind(ir.body, i) === K_CONTINUE, 1:nrows(ir.body))
        for threshold in (100, 1000)
            if back <= 1
                @test cost(ir, threshold) == cost(code, threshold)
            else
                @test cost(ir, threshold) <= cost(code, threshold)
            end
        end
    end
    @test cost(optimized(Finish.caught, (Vector{Int},))) == Int(Compiler.MAX_INLINE_COST)
    # Each region to which control goes back costs 40, however often it does.
    @test cost(parse_ir("""
        func(%f, %x::Int, %c::Bool) {
            loop ^l (%x) {
                param %i::Int
                if ^i %c {
                    continue ^l (%i)
                } else {
                    continue ^l (%x)
                }
                unreachable
            }
            unreachable
        }""")) == 40
    regions(back) = parse_ir("""
        func(%f, %x::Int, %c::Bool) {
            loop ^l {
                continue ^l.2
            } also {
                if ^i %c {
                    continue ^l.2
                } else {
                    $back
                }
                unreachable
            }
            unreachable
        }""")
    @test cost(parse_ir("func(%f) {\n loop ^l {\n continue ^l.2\n } also {\n return 1\n }\n unreachable\n }")) == 10 # the least there is
    @test cost(regions("return 1")) == 40
    @test cost(regions("continue ^l")) == 80
    @test cost(regions("continue ^l"), 79) == Int(Compiler.MAX_INLINE_COST)
end

# Each row costs what the statement costs that stands for it.
@testset "cost of rows" begin
    params = Compiler.OptimizationParams()
    objects = Any[calledinstance(+, (Int, Int)), Finish, Expr(:foreignglobal, QuoteNode(:jl_n_threads))]
    mul = "(%x, %x)::Int"
    for lines in ("%a = invoke_modify &1 modifyglobal!(&2, :KEPT, +, %x)", "%a = invoke &1 +(%x, 1)::Int", "%a = invoke &1 +(%x, 1)::Union{}",
            "%a = foreignglobal &3 ()", "setglobal @Main.x %x", "%a = copyast %y", "%a = new Some{Int}(%x)::Some{Int}",
            "try (undef) {\n exit\n } catch {\n param %e\n exit\n }",
            # an intrinsic: with its type widened, a wrong number of arguments, and arguments that are constants
            "%g = getglobal @Base.mul_int::Core.IntrinsicFunction\n %a = call %g$mul",
            "%g = sparam 1::Core.IntrinsicFunction\n %a = call %g$mul", "%a = call Base.mul_int(%x)", "%a = call Base.sdiv_int(%x, 2)::Int",
            "%a = call Base.sdiv_int(%y, 2)::Int", "%a = call Base.sitofp(Float64, %x)::Float64", "%a = call Base.sqrt_llvm(2.0)::Float64",
            # a builtin
            "%a = call getglobal(%y, :x)", "%a = call Core.memoryrefget(%m, :not_atomic, true)::Int", "%a = call Core.memoryrefget(%y, :not_atomic, true)",
            "%a = call Core.memoryrefset!(%m, 1, :not_atomic, true)", "%a = call Core.memoryrefset!(%y, 1, :not_atomic, true)",
            "%a = call typeassert(%y, Int)::Int", "%a = call typeassert(%y, %y)", "%a = call Core._apply_iterate(iterate, tuple, %y)",
            "%a = call Core._apply_iterate(iterate, sin, %y)", "%a = call Core._apply_iterate(iterate, sin, %y)::Union{}", "%a = call invoke(%y, Tuple{Int}, 1)",
            # something else
            "%a = call %y(1)", "%a = call %y(1)::Union{}")
        ir = parse_ir("func(%f, %x::Int, %y::Any, %m::MemoryRef{Int}) {\n $lines\n return 1\n }"; objects)
        ir.sptypes = Compiler.VarState[Compiler.VarState(Compiler.Const(Base.mul_int), 0, false)]
        code = export_ircode(ir)
        total(costs) = foldl(Compiler.plus_saturate, costs)
        want = total([Compiler.statement_or_branch_cost(code.stmts.stmt[s], s, code, code.sptypes, params) for s in 1:length(code.stmts)])
        @test (lines, total([Compiler.rowcost(ir, i, params) for i in 1:nrows(ir.body)])) == (lines, want)
    end
    # a constant as a statement, which code that is not stored does not have
    ir = parse_ir("func(%f, %x::Int) {\n %g = refine @Base.mul_int::Core.IntrinsicFunction\n %a = call %g(%x, %x)::Int\n return %a\n }")
    @test Compiler.rowcost(ir, 4, params) == Compiler.T_IFUNC_COST[reinterpret(Int32, Base.mul_int) + 1]
    # what a package means is never inlined
    @test Compiler.rowcost(parse_ir("func(%f, %x::Int) {\n %a = ext :none(%x)\n return %a\n }"), 3, params) == typemax(Int)
end

# The body is stored without an `IRCode` between: the same as with one.
@testset "stored" begin
    for (f, types) in FUNCTIONS
        opt = inferred(calledinstance(f, types))
        ir = optimized(f, types)
        a, b = copy(opt.src), copy(opt.src)
        before = shown(ir)
        @test Compiler.ir_to_codeinf!(a, ir) === a
        @test shown(ir) == before
        Compiler.ir_to_codeinf!(b, export_ircode(ir))
        for field in fieldnames(Core.CodeInfo)
            x, y = getfield(a, field), getfield(b, field)
            @test x === y || field === :debuginfo && (x.codelocs, x.edges) == (y.codelocs, y.edges) || isequal(x, y) || string(x) == string(y)
        end
    end
end

@testset "inlining a result that is not stored yet" begin
    mi = calledinstance(Finish.summed, (Vector{Int},))
    opt = inferred(mi)
    result = optimized(Finish.summed, (Vector{Int},))
    before = shown(result)
    Compiler.finishopt!(NativeInterpreter(), opt, result)
    ir = runpass(parse_ir("func(%f, %v::Vector{Int}) {\n %x = invoke &1 summed(%v)::Int\n %y = invoke &1 summed(%v)::Int\n %z = call +(%x, %y)::Int\n return %z\n }"; mod=Finish, objects=Any[mi])) do p, state
        foreach(d -> Compiler.inline_row!(p, state, d, Compiler.inlinecallee(mi, opt)), 3:4)
    end
    @test !any(i -> kind(ir.body, i) === K_INVOKE && auxvalue(ir.body, i) === mi, 1:nrows(ir.body))
    @test compile(ir)([1, -2, 5, 7]) == 16
    @test opt.optresult.ir === result && shown(result) == before
end
