# This file is a part of Julia. License is MIT: https://julialang.org/license

# To run a body natively: exported, and compiled as it is, without inference or optimizer.

const TEMPLATE = only(code_lowered(identity, (Any,)))

"A `CodeInfo` for the parameters of `ir`, of which nothing but the statements is missing."
function like(ir::IR)
    src = copy(TEMPLATE)
    ps = params(ir.body, 1)
    src.nargs = length(ps)
    src.slotnames = Symbol[Symbol(:x, k) for k in 1:length(ps)]
    src.slotflags = zeros(UInt8, length(ps))
    src.slottypes = Any[Compiler.widenconst(rowtype(ir, p)) for p in ps]
    return src
end

"A function that does what `ir` does. The first parameter of `ir` is the function, and must not be used."
function compile(ir::IR)
    src = Compiler.export_codeinfo(ir, like(ir))
    @assert !any(x -> usesself(x), src.code)
    src.rettype = Any
    src.slottypes[1] = Tuple{} # what a closure has there: its captures
    src.min_world, src.max_world = 1, typemax(UInt)
    argt = Tuple{src.slottypes[2:end]...}
    return Base.Experimental.generate_opaque_closure(argt, Union{}, Any, src, Int(src.nargs) - 1, false)
end
usesself(@nospecialize x) =
    x isa Core.Argument ? x.n == 1 : x isa Expr ? any(usesself, x.args) :
    x isa Core.PhiNode ? any(k -> isassigned(x.values, k) && usesself(x.values[k]), eachindex(x.values)) :
    x isa Union{Core.ReturnNode,Core.PiNode,Core.UpsilonNode} ? isdefined(x, :val) && usesself(x.val) :
    x isa Core.GotoIfNot ? usesself(x.cond) : x isa Core.EnterNode && isdefined(x, :scope) && usesself(x.scope)
