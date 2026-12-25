# This file is a part of Julia. License is MIT: https://julialang.org/license

"""
    UnifiedIR

A function body as a table of statements and a tree of regions.

This module is loaded before the compiler can infer anything, and needs nothing from
`Compiler`: a test loads it alone. So there is no `Dict`, no `@enum` and no printing in it
(`show.jl` is loaded later, like `ssair/show.jl`), and as in `Compiler` an assignment to a
field does not convert the value.

The functions that `tables.jl`, `builder.jl`, `edit.jl` and `plan.jl` document are the interface for passes.
How the rows are packed is private to this module: `verify.jl`, the import (`import.jl`,
`importrows.jl`) and the export (`export.jl`) read the tables directly.
"""
baremodule UnifiedIR

using Core.IR
using Base

import Base: copy, empty!, getindex, isempty, iterate, length, resize!, size

const getproperty = Core.getfield
const setproperty! = Core.setfield!

function include(x::String)
    if !isdefined(Base, :end_base_include)
        # During bootstrap, all includes are relative to `base/`
        x = Base.strcat(Base.strcat(Base.DATAROOT, "julia/Compiler/src/unified/"), x)
    end
    Base.include(UnifiedIR, x)
end

include("tables.jl")
include("builder.jl")
include("edit.jl")
include("plan.jl")
include("verify.jl")
include("cfg.jl")
include("import.jl")
include("importrows.jl")
include("export.jl")

if isdefined(Base, :end_base_include)
    include("show.jl")
end # else `load_irshow!` does it

end # baremodule UnifiedIR
