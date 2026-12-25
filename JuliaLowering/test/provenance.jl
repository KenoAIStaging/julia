using JuliaLowering: compress_sbt, uncompress_sbt, SourceByteTable,
    add_debuginfo!

test_mod = Module()

function test_byte_precise(di::Core.DebugInfo, nstmts::Int)
    for i in 1:nstmts
        sl = Base.Compiler.source_location(di, i)
        @test sl.byte > 0      context=di
        @test sl.byte_end > 0  context=di
        @test sl.col > 0       context=di
        @test sl.col_end > 0   context=di
        @test sl.line > 0      context=di
        @test sl.line_end > 0  context=di
    end
end

@testset "SourceByteTable roundtrip" begin
    st_thunk = jl_lower(test_mod, JuliaSyntax.parsestmt(SyntaxTree, "1 + 2 - \n 3"); edition=JL_NEW_EDITION)
    st = st_thunk[1]
    JuliaLowering.@jl_assert head(st_thunk) === :thunk &&
        head(st) === :code_info (st_thunk, "fix this brittle test")
    add_debuginfo!(st)
    csbt = st.meta[:debuginfo]
    usbt = uncompress_sbt(csbt)
    cusbt = compress_sbt(usbt)
    @test csbt isa Core.DebugInfo
    @test usbt isa SourceByteTable
    @test cusbt isa String
    @test cusbt === csbt.linetable

    @test length(usbt.spans) <= numchildren(st[2]) # lhs is unique locs
    test_byte_precise(csbt, numchildren(st[2]))
end

@testset "Attaching DebugInfo to methods" begin
    local f = JuliaLowering.include_string(test_mod, """
    function f_with_debuginfo(x)
        show(x)
        map(a->a+1, x)
    end
    """)
    di = methods(f)[1].debuginfo
    @test di.linetable isa String
    let nstmts = length(Base._uncompressed_ir(methods(f)[1]).code)
        test_byte_precise(di, nstmts)
    end
end

@testset "Assignments sunk into blocks are located at their last expressions" begin
    function frames_to(f, name)
        frames = try
            Base.invokelatest(f, 1)
            @test false=="expected error"
        catch
            stacktrace(catch_backtrace())
        end
        return frames[1:findfirst(x->x.func===name, frames)]
    end

    let f = JuliaLowering.include_string(test_mod, """
        function f_assign_block_value(x)
            v = begin
                y = x
                sin(y, "a")
            end
            return v
        end
        """)
        fl = Base.StackTraces.frame_location(last(frames_to(f, :f_assign_block_value)))
        @test (fl.line, fl.col) == (4, 9)
    end
    let f = JuliaLowering.include_string(test_mod, raw"""
        macro assign_block(ex)
            quote
                v = $(esc(ex))
                v
            end
        end
        function f_assign_block(x)
            @assign_block begin
                y = x
                sin(y, "a")
            end
        end
        """)
        frames = frames_to(f, :f_assign_block)
        @test frames[end-1].func === Symbol("macro expansion")
        @test Base.StackTraces.frame_location(frames[end-1]).line == 10
    end
    let f = JuliaLowering.eval(test_mod, Meta.parse("""
        function f_assign_block_parsed(x)
            @assign_block begin
                y = x
                sin(y, "a")
            end
        end
        """))
        frames = frames_to(f, :f_assign_block_parsed)
        @test frames[end-1].func === Symbol("macro expansion")
        @test Base.StackTraces.frame_location(frames[end-1]).line == 4
    end
    let f = JuliaLowering.eval(
            test_mod,
            Expr(:function, Expr(:call, :f_assign_block_expr, :x),
                 Expr(:block,
                      LineNumberNode(100, :myfile),
                      Expr(:(=), :v, Expr(:block,
                                          LineNumberNode(200, :myfile),
                                          :(y = x),
                                          LineNumberNode(300, :myfile),
                                          :(sin(y, "a")))),
                      :v)))
        fl = Base.StackTraces.frame_location(last(frames_to(f, :f_assign_block_expr)))
        @test fl.line == 300
    end
end

@testset "Stack traces can read our debuginfo" begin
    f_errors = JuliaLowering.eval(
        test_mod,
        Expr(:function, Expr(:call, :func_throws_at_myfile_200),
             Expr(:block,
                  LineNumberNode(100, :myfile),
                  LineNumberNode(200, :myfile),
                  Expr(:call, :error, "foo"),
                  LineNumberNode(300, :myfile),
                  :(return y * 2))))
    frames = try
        f_errors()
        @test false=="expected error"
    catch err
        stacktrace(catch_backtrace())
    end
    myframe_i = findfirst(x->x.func==:func_throws_at_myfile_200, frames)
    @test myframe_i == 2
    # TODO: line field may disappear
    @test frames[myframe_i].line == 200
end

@testset "Methods and modules given to a macro" begin
    # (func, line) of the frames from the caller of `error` to the function whose
    # name matches `last_name`, when `name` is called
    function thrown_frames(mod, name, last_name=Regex("^$name\$"))
        frames = try
            Base.invokelatest(@invokelatest(getglobal(mod, name)), "")
            @test false=="expected error"
        catch
            stacktrace(catch_backtrace())
        end
        i = findfirst(f->occursin(last_name, string(f.func)), frames)
        return [(f.func, f.line) for f in frames[2:i]]
    end
    mexp = Symbol("macro expansion")
    code = """
        macro as_is(ex)
            esc(ex)
        end
        macro in_block(ex)
            quote
                nothing
                \$(esc(ex))
            end
        end
        macro def(name)
            :(\$(esc(name))(x) = error(x))     # 11
        end

        "doc"
        function documented(x)
            y = x
            error(y)                          # 17
        end

        "doc"
        documented_short(x) = error(x)        # 21

        "doc"
        struct Documented
            a
            Documented(x) = error(x)          # 26
        end

        "doc"
        @generated function documented_gen(x)
            error("in the generator")         # 31
        end

        @in_block function surrounded(x)
            error(x)                          # 35
        end

        @as_is @in_block function surrounded_twice(x)
            error(x)                          # 39
        end

        @static if true
            "doc"
            function static_documented(x)
                f = y -> error(y)             # 45
                f(x)                          # 46
            end

            function static_macro(x)
                @in_block begin               # 50
                    error(x)                  # 51
                end
            end

            @def static_defined               # 55
        end

        @def defined                          # 58
        """
    # Locations are byte ranges in the first case, and lines in the second
    @testset "$(typeof(ex))" for ex in (
            JuliaSyntax.parseall(SyntaxTree, code; filename="margs.jl"),
            Meta.parseall(code; filename="margs.jl"))
        mod = Module()
        JuliaLowering.eval(mod, ex)
        @test thrown_frames(mod, :documented) == [(:documented, 17)]
        @test thrown_frames(mod, :documented_short) == [(:documented_short, 21)]
        @test thrown_frames(mod, :Documented) == [(:Documented, 26)]
        @test last.(thrown_frames(mod, :documented_gen, r"documented_gen@generator")) ==
            [31]
        @test thrown_frames(mod, :surrounded) == [(:surrounded, 35)]
        @test thrown_frames(mod, :surrounded_twice) == [(:surrounded_twice, 39)]
        let frames = thrown_frames(mod, :static_documented)
            @test last.(frames) == [45, 46]
            @test mexp ∉ first.(frames)
        end
        # Macros that are used in the method, or define it, still have a frame
        @test thrown_frames(mod, :static_macro) == [(mexp, 51), (:static_macro, 50)]
        @test thrown_frames(mod, :static_defined) == [(mexp, 11), (:static_defined, 55)]
        @test thrown_frames(mod, :defined) == [(mexp, 11), (:defined, 58)]
    end

    let mod = Module()
        JuliaLowering.include_string(mod, """
            "doc"
            module Documented
                f(x) = error(x)               # 3
                const toplevel_frames = try
                    error()                   # 5
                catch
                    stacktrace(catch_backtrace())
                end
            end
            """, "margs.jl")
        mod = @invokelatest mod.Documented
        @test thrown_frames(mod, :f) == [(:f, 3)]
        frame = @invokelatest(mod.toplevel_frames)[2]
        @test (frame.func, frame.line) == (Symbol("top-level scope"), 5)
    end
end
