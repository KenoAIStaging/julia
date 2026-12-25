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

@testset "Stack traces show each macro call in the user's code" begin
    # (func, file, line) of the frames from the caller of `error` to `f`
    function throwing_frames(f)
        frames = try
            Base.invokelatest(f, 1)
            @test false=="expected error"
        catch
            stacktrace(catch_backtrace())
        end
        i = findfirst(x->x.func===nameof(f), frames)
        return [(x.func, x.file, x.line) for x in frames[2:i]]
    end
    m_exp = Symbol("macro expansion")

    JuliaLowering.include_string(test_mod, raw"""
    macro prov_block(ex)
        quote
            r = $(esc(ex))
            r
        end
    end
    macro prov_indirect(ex)
        :(@prov_block $(esc(ex)))
    end
    """, "macros.jl")

    JuliaLowering.include_string(test_mod, raw"""
    function f_macro_in_macro(x)
        @prov_indirect begin
            y = x
            @prov_indirect error("line 4")
        end
    end
    function f_macro_in_macro2(x)
        @prov_indirect @prov_block begin
            y = x
            @prov_indirect @prov_block error("line 10")
        end
    end
    function f_macro_in_closure(x)
        @prov_block foreach(x) do y
            @prov_block error("line 15")
        end
    end
    """, "user.jl")
    # No frame for the `@prov_block` which is in `@prov_indirect`
    @test throwing_frames(test_mod.f_macro_in_macro) == [
        (m_exp, Symbol("macros.jl"), 3)
        (m_exp, Symbol("user.jl"), 4)
        (:f_macro_in_macro, Symbol("user.jl"), 2)
    ]
    # Only one frame for macro calls on the same line
    @test throwing_frames(test_mod.f_macro_in_macro2) == [
        (m_exp, Symbol("macros.jl"), 3)
        (m_exp, Symbol("user.jl"), 10)
        (:f_macro_in_macro2, Symbol("user.jl"), 8)
    ]
    @test (Symbol("user.jl"), 15) in
        [x[2:3] for x in throwing_frames(test_mod.f_macro_in_closure)]
end

@testset "Lines of functions with interpolated code" begin
    # Evaluate the definition of a function after replacing EX in it, and return
    # the location of its frame when it throws
    function thrown_at(replacement, str)
        replace_ex(st) = !is_leaf(st) ?
            @mknode(st; children=map(replace_ex, children(st))) :
            st.value == "EX" ? replacement(st) : st
        f = JuliaLowering.eval(test_mod, replace_ex(
            JuliaSyntax.parsestmt(SyntaxTree, str; filename="caller.jl")))
        try
            Base.invokelatest(f, 1)
            @test false=="expected error"
        catch
            frames = stacktrace(catch_backtrace())
            fr = frames[findfirst(x->x.func===nameof(f), frames)]
            return (fr.file, fr.line)
        end
    end

    # As in `@eval f(x) = $ex`.  A macro call in `ex` keeps its LineNumberNode,
    # but the function should be shown at the `$ex`.
    ex = Expr(:macrocall, GlobalRef(Base, Symbol("@assert")),
              LineNumberNode(200, "callee.jl"), :(x > 1))
    interpolate_ex(st) = JuliaLowering.expr_to_est(ex, st)
    @test thrown_at(interpolate_ex, "f_interp_first(x) =\n EX") ==
        (Symbol("caller.jl"), 2)
    @test thrown_at(interpolate_ex, "function f_interp(x)\n y = x\n EX\n end") ==
        (Symbol("caller.jl"), 3)

    # If only a location in another file is known, use the statement before, or
    # the location of the function body
    foreign_ex = JuliaLowering.expr_to_est(
        :(error("foo")), LineNumberNode(200, "callee.jl"))
    @test thrown_at(_->foreign_ex, "function f_foreign_first(x)\n EX\n end") ==
        (Symbol("caller.jl"), 1)
    @test thrown_at(_->foreign_ex, "function f_foreign(x)\n y = x\n EX\n end") ==
        (Symbol("caller.jl"), 2)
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
