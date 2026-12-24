# This file is a part of Julia. License is MIT: https://julialang.org/license

# Tests that GC pointers that are live into the handler of a `try` escape at its `setjmp`

# RUN: julia --startup-file=no %s %t && llvm-link -S %t/* -o %t/module.ll
# RUN: cat %t/module.ll | FileCheck %s

include(joinpath("..", "testhelpers", "llvmpasses.jl"))

@noinline maythrow(b::Bool) = b ? error() : nothing

# COM: Without this, no GC pointer would be live into the handler directly
@inline function store!(r, x, b)
    try
        r[] = x
        maythrow(b)
    catch
    end
    nothing
end

# COM: An object that is used after the handler
function used(b::Bool)
    r = Ref(1)
    store!(r, 2, b)
    return r[]
end
# CHECK-LABEL: define {{.*}} @julia_used
# CHECK: [[OBJ:%.*]] = call {{.*}}ptr addrspace(10) @julia.gc_alloc_obj
# CHECK: setjmp{{.*}}) #{{[0-9]+}} [ "julia.live_into_handler"(
# CHECK-SAME: ptr addrspace(10) [[OBJ]]
emit(used, Bool)

# COM: An object that is used after the handler through a pointer to it
@inline function store_ptr!(p, x, b)
    try
        unsafe_store!(p, x)
        maythrow(b)
    catch
    end
    nothing
end
function preserved(b::Bool)
    r = Ref(1)
    GC.@preserve r begin
        p = Base.unsafe_convert(Ptr{Int}, r)
        store_ptr!(p, 2, b)
        return unsafe_load(p)
    end
end
# CHECK-LABEL: define {{.*}} @julia_preserved
# CHECK: [[OBJ:%.*]] = call {{.*}}ptr addrspace(10) @julia.gc_alloc_obj
# CHECK: setjmp{{.*}}) #{{[0-9]+}} [ "julia.live_into_handler"(
# CHECK-SAME: ptr addrspace(10) [[OBJ]]
emit(preserved, Bool)

# COM: An object that only the body uses
@inline function local_object(b)
    try
        r = Ref{Any}(b)
        Base.donotdelete(r)
        maythrow(b)
    catch
    end
    nothing
end
function unused(b::Bool)
    local_object(b)
    return 0
end
# CHECK-LABEL: define {{.*}} @julia_unused
# CHECK-NOT: julia.live_into_handler
# CHECK: ret i64 0
emit(unused, Bool)
