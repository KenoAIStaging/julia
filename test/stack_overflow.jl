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

# A handler of `recurse` that is close to the end of the stack must not overflow the stack again when it
# saves the backtrace, here with a collection due, or when it is popped, which happens for some of the
# `n` in `shifted`. The Windows code has no fix for this.
if !Sys.iswindows()
    code = """
        recurse(alloc) = try
            Base.inferencebarrier(recurse)(alloc)
        catch
            alloc && Ref(1)
        end
        # macOS has no fix for this. Overflow the stack without a handler close to its end first: if the
        # GC uses `malloc` (not mimalloc), another overflow inside of it leaves its lock held.
        overflow() = overflow()
        Sys.isapple() && try overflow() catch end
        shifted(n) = n == 0 ? recurse(false) : (shifted(n - 1); nothing)
        foreach(shifted, 0:47)
        function collecting()
            finalizer(_ -> recurse(false), Ref(0)) # overflows the stack, so it must not run on the signal stack
            GC.enable(false)
            zeros(10^7)
            GC.enable(true) # the next allocation collects
            recurse(true)
        end
        Sys.isapple() || collecting()
        """
    @test success(pipeline(`$(Base.julia_cmd()) -e $code`; stderr=devnull))
end
