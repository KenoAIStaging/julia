# This file is a part of Julia. License is MIT: https://julialang.org/license

# deep copying

# Note: deepcopy_internal(::Any, ::IdDict) is
#       only exposed for specialization by libraries

"""
    deepcopy(x)

Create a deep copy of `x`: everything is copied recursively, resulting in a fully
independent object. For example, deep-copying an array creates deep copies of all
the objects it contains and produces a new array with the consistent relationship
structure (e.g., if the first two elements are the same object in the original array,
the first two elements of the new array will also be the same `deepcopy`ed object).
Calling `deepcopy` on an object should generally
have the same effect as serializing and then deserializing it.

Raw pointers ([`Ptr`](@ref), [`Cstring`](@ref) and [`Cwstring`](@ref)) become null pointers in the
copy, wherever they are stored. A pointer does not tell who owns the memory, so a copied pointer
could still be used after `x` has freed the memory, for example in a [`finalizer`](@ref).

User-defined types can override the default `deepcopy`
behavior by defining a specialized version of the function
`deepcopy_internal(x::T, dict::IdDict)` (which shouldn't otherwise be used),
where `T` is the type to be specialized for, and `dict` keeps track of objects copied
so far within the recursion. Within the definition, `deepcopy_internal` should be used
in place of `deepcopy`, and the `dict` variable should be
updated as appropriate before returning. This isn't normally necessary, except for types that
own memory or other resources outside of Julia, or whose pointers remain valid for the copy.
For example, a type `Buffer` that owns memory allocated by a C library, and has a `copy` method
that allocates new memory, can support `deepcopy` with

```julia
Base.deepcopy_internal(b::Buffer, dict::IdDict) = get!(() -> copy(b), dict, b)::Buffer
```

!!! compat "Julia 1.15"
    Before Julia 1.15, raw pointers were copied unchanged, and `deepcopy_internal` was not called
    for values of an [`isbits`](@ref) type that contains a pointer.

!!! warning
    It is better to avoid this function in favor of custom `copy` methods or use-case-specific
    copying functions. `deepcopy` is slow and can easily copy too many objects, or generate an
    object that violates invariants, since it does not respect abstraction boundaries.
"""
function deepcopy(@nospecialize x)
    isplainbitstype(typeof(x)) && return x
    return deepcopy_internal(x, IdDict())::typeof(x)
end

# Whether values of type `T` are returned as they are: `T` is an isbits type without raw pointers.
# `deepcopy_internal` is called for the values of every other type, so that a type with pointers
# can overload it.
@assume_effects :foldable function isplainbitstype(@nospecialize T)
    isbitstype(T) || return false
    T = T::DataType
    # `T <: Ptr` would be much slower when this runs for each value of an abstractly typed field
    (T.name === typename(Ptr) || T === Cstring || T === Cwstring) && return false
    prev = Union{}
    for ft in datatype_fieldtypes(T)
        ft === prev && continue # tuples can have many fields of the same type
        isplainbitstype(ft) || return false
        prev = ft
    end
    return true
end

# The memory belongs to somebody else, who may free it while the copy is still in use
deepcopy_internal(x::Union{Ptr,Cstring,Cwstring}, stackdict::IdDict) = typeof(x)(C_NULL)

deepcopy_internal(x::Union{Symbol,Core.MethodInstance,Method,GlobalRef,DataType,Union,UnionAll,Task,Regex,
                           Core.CancellationTokenSource},
                  stackdict::IdDict) = x
deepcopy_internal(x::Tuple, stackdict::IdDict) =
    ntuple(i->deepcopy_internal(x[i], stackdict), length(x))
deepcopy_internal(x::Module, stackdict::IdDict) = error("deepcopy of Modules not supported")
# the values belong to other threads, which can change them during the copy
deepcopy_internal(x::OncePerThread, stackdict::IdDict) = error("deepcopy of OncePerThread not supported")

# These refer to objects of the operating system or the runtime that cannot be duplicated
deepcopy_internal(x::Union{IOStream,PipeEndpoint,TTY,Process,CFunction}, stackdict::IdDict) = x

# The pointers of an opaque closure are to compiled code, which is never freed
function deepcopy_internal(x::Core.OpaqueClosure, stackdict::IdDict)
    T = typeof(x)
    flds = Any[getfield(x, i) for i in 1:nfields(x)]
    flds[fieldindex(T, :captures)] = deepcopy_internal(x.captures, stackdict)
    return ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), T, flds, length(flds))::T
end

function deepcopy_internal(x::SimpleVector, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    y = Core.svec(Any[deepcopy_internal(x[i], stackdict) for i = 1:length(x)]...)
    stackdict[x] = y
    return y
end

function deepcopy_internal(x::String, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    y = GC.@preserve x unsafe_string(pointer(x), sizeof(x))
    stackdict[x] = y
    return y
end

function deepcopy_internal(@nospecialize(x), stackdict::IdDict)
    T = typeof(x)::DataType
    nf = nfields(x)
    if ismutable(x)
        if haskey(stackdict, x)
            return stackdict[x]::typeof(x)
        end
        y = ccall(:jl_new_struct_uninit, Any, (Any,), T)
        stackdict[x] = y
        for i in 1:nf
            if isdefined(x, i)
                xi = getfield(x, i)
                if !isplainbitstype(typeof(xi))
                    xi = deepcopy_internal(xi, stackdict)::typeof(xi)
                end
                ccall(:jl_set_nth_field, Cvoid, (Any, Csize_t, Any), y, i-1, xi)
            end
        end
    elseif nf == 0 || isplainbitstype(T)
        y = x
    else
        flds = Vector{Any}(undef, nf)
        for i in 1:nf
            if isdefined(x, i)
                xi = getfield(x, i)
                if !isplainbitstype(typeof(xi))
                    xi = deepcopy_internal(xi, stackdict)::typeof(xi)
                end
                flds[i] = xi
            else
                nf = i - 1 # rest of tail must be undefined values
                break
            end
        end
        y = ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), T, flds, nf)
    end
    return y::T
end

function deepcopy_internal(x::Memory, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    _deepcopy_memory_t(x, eltype(x), stackdict)
end

function _deepcopy_memory_t(@nospecialize(x::Memory), T, stackdict::IdDict)
    if isplainbitstype(T)
        return (stackdict[x]=copy(x))
    end
    dest = typeof(x)(undef, length(x))
    stackdict[x] = dest
    xr = memoryref(x)
    dr = memoryref(dest)
    for i = 1:length(x)
        xi = Core.memoryrefnew(xr, i, false)
        if Core.memoryref_isassigned(xi, :not_atomic, false)
            xi = Core.memoryrefget(xi, :not_atomic, false)
            if !isplainbitstype(typeof(xi))
                xi = deepcopy_internal(xi, stackdict)::typeof(xi)
            end
            di = Core.memoryrefnew(dr, i, false)
            Core.memoryrefset!(di, xi, :not_atomic, false)
        end
    end
    return dest
end
function deepcopy_internal(x::AtomicMemory, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    dest = typeof(x)(undef, length(x))
    stackdict[x] = dest
    for i = 1:length(x)
        if isassigned(x, i)
            xi = @atomic :monotonic x[i]
            if !isbits(xi)
                xi = deepcopy_internal(xi, stackdict)::typeof(xi)
            end
            @atomic :monotonic dest[i] = xi
        end
    end
    return dest
end
function deepcopy_internal(x::Array{T, N}, stackdict::IdDict) where {T, N}
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    y = stackdict[x] = Array{T, N}(undef, ntuple(Returns(0), Val{N}()))
    setfield!(y, :ref, deepcopy_internal(x.ref, stackdict))
    setfield!(y, :size, x.size)
    y
end
function deepcopy_internal(x::GenericMemoryRef, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    mem = getfield(x, :mem)
    dest = memoryref(deepcopy_internal(mem, stackdict)::typeof(mem))
    i = memoryrefoffset(x)
    i == 1 || (dest = Core.memoryrefnew(dest, i, true))
    return dest
end


function deepcopy_internal(x::Union{Dict,IdDict}, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end

    if isplainbitstype(eltype(x))
        return (stackdict[x] = copy(x))
    end

    dest = empty(x)
    stackdict[x] = dest
    for (k, v) in x
        dest[deepcopy_internal(k, stackdict)] = deepcopy_internal(v, stackdict)
    end
    dest
end

function deepcopy_internal(x::AbstractLock, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    y = typeof(x)()
    stackdict[x] = y
    return y
end

function deepcopy_internal(x::GenericCondition, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    y = typeof(x)(deepcopy_internal(x.lock, stackdict))
    stackdict[x] = y
    return y
end

# Core.WaitEntryN has a hidden variable-length slot tail that the generic
# path above - which allocates only the fixed datatype size - cannot
# reproduce (the GC would then scan a nonexistent tail). Allocate through
# the runtime allocator instead. The slots are transient registration
# state, meaningless outside the live wait registries (a copy is not
# enqueued anywhere), so the copy gets fresh, free slots
# (owner = nothing, next = nothing, aux = 0) rather than copies of the
# originals; the `task` reference is kept as-is (`deepcopy` of a Task is
# the identity, see above).
function deepcopy_internal(x::Core.WaitEntryN, stackdict::IdDict)
    if haskey(stackdict, x)
        return stackdict[x]::typeof(x)
    end
    y = WaitEntryN((@atomic :monotonic x.task), _nslots(x))
    stackdict[x] = y
    return y
end
