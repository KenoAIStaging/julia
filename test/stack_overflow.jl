# This file is a part of Julia. License is MIT: https://julialang.org/license

using Test

# helper function for returning stderr and stdout
# from running a command (ignoring failure status)
function readchomperrors(exename::Cmd)
    out = Base.PipeEndpoint()
    err = Base.PipeEndpoint()
    p = run(exename, devnull, out, err, wait=false)
    o = @async(readchomp(out))
    e = @async(readchomp(err))
    return (success(p), fetch(o), fetch(e))
end

let exename = Base.julia_cmd()
    @show readchomperrors(`$exename -e "f() = f(); f()"`)
    @show readchomperrors(`$exename -e "f() = f(); fetch(@async f())"`)
end

# Issue #49507: stackoverflow in type inference caused by close(::Channel, ::Exception)
@testset "close(::Channel, ::StackOverflowError)" begin
    ch = let result = Channel()
        foo() = try
            foo()
        catch e;
            close(result, e)
        end

        foo()  # This shouldn't fail with an internal stackoverflow error in inference.

        result
    end

    @test (try take!(ch) catch e; e; end) isa StackOverflowError
end

# `@threadcall` runs the function on a thread that Julia didn't create
const foreign_exception = Ref{Any}()
foreign_f(n) = 1 + Base.inferencebarrier(foreign_f)(n + 1)
foreign_g() = (try foreign_f(1) catch e; foreign_exception[] = e end; nothing)
if !Sys.isapple() # the stack limits of such a thread don't include its guard pages there
    @threadcall(@cfunction(foreign_g, Cvoid, ()), Cvoid, ())
    @test foreign_exception[] isa StackOverflowError
end
