# This file is a part of Julia. License is MIT: https://julialang.org/license

using Test
using Base.Threads

c = Channel{Symbol}() do c; put!(c, threadpool(current_task())); end
@test take!(c) === threadpool(current_task())
c = Channel{Symbol}(spawn = true) do c; put!(c, threadpool(current_task())); end
@test take!(c) === :default
c = Channel{Symbol}(threadpool = :interactive) do c; put!(c, threadpool(current_task())); end
@test take!(c) === :interactive
@test_throws ArgumentError Channel{Symbol}(threadpool = :foo) do c; put!(c, :foo); end

# Timer callbacks, for a timer created by a task in the default threadpool that isn't sticky
function timer_callback_threadpool(; kwargs...)
    fetch(@spawn :default begin
        c = Channel{Symbol}(1)
        Timer(_ -> put!(c, threadpool()), 0.001; kwargs...)
        take!(c)
    end)
end
@test timer_callback_threadpool() === :interactive
@test timer_callback_threadpool(spawn = nothing) === :interactive
@test timer_callback_threadpool(spawn = true) === :interactive
@test timer_callback_threadpool(spawn = :interactive) === :interactive
@test timer_callback_threadpool(spawn = :default) === :default
@test timer_callback_threadpool(spawn = false) === :default
