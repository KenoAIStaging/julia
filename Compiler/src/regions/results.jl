# This file is a part of Julia. License is MIT: https://julialang.org/license

# The two ends of inference on `UnifiedIR`: a frame for a method, and what the rest of the compiler gets from it.

using .UnifiedIR: K_CALL, NOVALUE, Operand, Plan, insertrow!, rowtype, terminator

mutable struct RegionCounts
    @atomic inferred::Int
    @atomic refused::Int
end
"How many frames have a `Source`, and how many were left to the other engine because their code was refused."
const REGION_COUNTS = RegionCounts(0, 0)

"""
    region_frame(result::InferenceResult, cache_mode::UInt8, interp)::Union{InferenceState,Nothing}

A frame that works on `UnifiedIR`, or `nothing` if the code is refused or absent: the caller then makes one of the other kind.
Both kinds may stand in one call stack and in one cycle. Any other exception is a mistake and is not caught.
"""
function region_frame(result::InferenceResult, cache_mode::UInt8, interp::AbstractInterpreter)
    mi = result.linfo
    def = mi.def
    # A thunk is inferred once, and with fewer calls: it is not worth a `Source`.
    def isa Method || return nothing
    try
        source = getsource(mi, get_inference_world(interp))
        source === nothing && return nothing
        # The rows for coverage are placed when code goes from inference to the optimizer, statement by statement.
        should_insert_coverage(def.module, source.src.debuginfo) && return nothing
        frame = InferenceState(result, source, cache_mode, interp)
        @atomic REGION_COUNTS.inferred += 1
        return frame
    catch e
        isa(e, UnifiedIR.ImportError) || rethrow()
        @atomic REGION_COUNTS.refused += 1
        return nothing
    end
end

"What holds for the value of a row from row `place` on, up to the end of the region that has it: its type is `typ` there."
mutable struct Narrowed
    const typ::Any
    const place::Int
    value::Operand # the `refine`, as soon as somebody has asked for it
    Narrowed(@nospecialize(typ), place::Int) = new(typ, place, NOVALUE)
end

"A region with facts: its last row, the length of `past` when it began, and the last list of facts in it that has been read."
struct NarrowedRegion
    last::Int
    height::Int
    facts::Union{Nothing,Fact}
end

"""
    Narrowing(lattice, plan)

For the walk of `inferred_ir`: which facts hold where it is. `now[i]` is the last fact about row `i`. At the end of a region those that it
has brought are gone: `past` has what was there before them. `open` are the regions with facts that are around, the innermost one last.
"""
mutable struct Narrowing{L<:AbstractLattice}
    const lattice::L
    const plan::Plan
    const now::Vector{Union{Nothing,Narrowed}}
    const seen::Vector{Int32} # for each row, the last list that had a fact about it
    lists::Int32 # how many lists have been read
    const past::Vector{Tuple{Int,Union{Nothing,Narrowed}}}
    const open::Vector{NarrowedRegion}
end
function Narrowing(𝕃::AbstractLattice, p::Plan)
    n = nrows(p.ir.body)
    now = Vector{Union{Nothing,Narrowed}}(undef, n)
    fill!(now, nothing)
    return Narrowing(𝕃, p, now, zeros(Int32, n), Int32(0), Tuple{Int,Union{Nothing,Narrowed}}[], NarrowedRegion[NarrowedRegion(n, 0, nothing)])
end

"The list `f` is known at row `place` in region `r`: where a segment starts, its first row that is no binder, or behind a row that has brought facts."
function narrow!(x::Narrowing, f::Union{Fact,Nothing}, r::Int, place::Int)
    while x.open[end].last < place
        height = pop!(x.open).height
        while length(x.past) > height
            row, old = pop!(x.past)
            x.now[row] = old
        end
    end
    f === nothing && return nothing
    list = (x.lists += Int32(1))
    around = x.open[end]
    last = terminator(x.plan.ir.body, r)
    if around.last == last
        x.open[end] = NarrowedRegion(last, around.height, f)
    else
        push!(x.open, NarrowedRegion(last, length(x.past), f))
    end
    # Lists share their tails. What has been read, in this region or in one around it, still counts.
    while f !== around.facts
        f = f::Fact
        row = f.row
        if x.seen[row] != list # the first one in the list counts
            x.seen[row] = list
            typ = widenslotwrapper(ignorelimited(f.typ))
            old = x.now[row]
            was = old === nothing ? ignorelimited(rowtype(x.plan, row)) : old.typ
            # A `refine` is a promise that control gets there, so nothing is said if it seems not to. A kind like `DataType` is worth
            # telling though it is not below the type of the row, a `Type{<:Tuple}`: see `refine`.
            if typ !== Bottom && !⊑(x.lattice, was, typ) && (iskindtype(typ) || ⊑(x.lattice, typ, was))
                push!(x.past, (row, old))
                x.now[row] = Narrowed(typ, place)
            end
        end
        f = f.next
        f === nothing && break
    end
    return nothing
end

"What a use of `v` names here: `v`, or a `refine` of it if more is known."
function narrowed!(x::Narrowing, v::Operand)
    isrow(v) || return v
    known = x.now[rowof(v)]
    known === nothing && return v
    if known.value === NOVALUE
        known.value = insertrow!(x.plan, known.place, K_REFINE, (v,), known.typ, UnifiedIR.FLAGS_VALUE)
    end
    return known.value
end

"A type without `Conditional` and `MustAlias` that still says which frames have limited it."
function widenwrapped(@nospecialize(typ))
    isa(typ, LimitedAccuracy) || return widenslotwrapper(typ)
    return LimitedAccuracy(widenslotwrapper(typ.typ), typ.causes)
end

"The body of `frame` with its types, flags and infos. It owns all but the infos and what the literals are."
function typedbody(frame::InferenceState)
    source = (frame.regions::RegionState).source
    b = copy(source.ir.body)
    n = nrows(b)
    types = Vector{Any}(undef, n)
    infos = UnifiedIR.NOTYPES
    for i in 1:n
        typ = frame.ssavaluetypes[i]
        k = kind(b, i)
        types[i] = UnifiedIR.isterminator(k) || isoperation(k) || k === K_STASH ? Any : typ === NOT_FOUND ? Bottom : widenwrapped(typ)
        info = frame.stmt_info[i]
        if info !== NoCallInfo()
            infos === UnifiedIR.NOTYPES && (infos = fill!(Vector{Any}(undef, n), nothing))
            infos[i] = info
        end
    end
    # A location names a statement of the lowered code, whose lines are in what the locations of `source.src` lead to.
    lines = DebugInfoStream(frame.linfo, source.src.debuginfo.linetable::DebugInfo, 0)
    return UnifiedIR.IR(b, types, frame.ssaflags, infos, UnifiedIR.NOCOLUMNS, frame.sptypes, frame.valid_worlds, nothing, lines, source.ir.meta)
end

"""
    inferred_ir(interp, frame::InferenceState)::UnifiedIR.IR

A body of its own for the optimizer: types without `Conditional` and `MustAlias`, flags and infos per row. Where a fact is narrower than
the type of its row, at the start of a segment or behind the row that brought it, a `refine` stands there if a later row uses it. Control ends with an `unreachable` after a row
of type `Union{}` and where no edge got to; an `if` that cannot throw and has one live arm is that arm, one that always throws
is a `typeassert`; a handler that nothing reaches is gone. If a call goes with that, its edges are added to those of the frame.
"""
function inferred_ir(interp::AbstractInterpreter, frame::InferenceState)
    regions = frame.regions::RegionState
    ir = typedbody(frame)
    b = ir.body
    p = Plan(ir)
    known = nothing
    dead = 0 # up to this row, nothing is left
    for s in 1:length(frame.cfg.blocks)
        rows = frame.cfg.blocks[s].stmts
        i = first(rows)
        i > dead || continue
        while i <= last(rows) && isbinder(kind(b, i))
            i += 1
        end
        i > last(rows) && continue # a body without anything but its parameters: not from a lowering
        r = regionof(b, first(rows))
        env = regions.entry[s]
        if env === nothing
            dead = droprest!(p, i, r)
            continue
        end
        env.facts === nothing || known !== nothing || (known = Narrowing(optimizer_lattice(interp), p))
        known === nothing || narrow!(known, env.facts, r, i)
        while i <= last(rows)
            if known !== nothing
                for q in 1:noperands(b, i)
                    v = operand(b, i, q)
                    w = narrowed!(known, v)
                    w === v || UnifiedIR.setoperand!(p, i, q, w)
                end
            end
            k = kind(b, i)
            if frame.ssavaluetypes[i] === Bottom
                if k === K_IF
                    insertrow!(p, i, K_CALL, (UnifiedIR.literalval!(p, Core.typeassert), operand(b, i, 1), UnifiedIR.literalval!(p, Bool)), Bottom)
                    dead = droprest!(p, i, r)
                else
                    UnifiedIR.cutafter!(p, i)
                    dead = terminator(b, r)
                end
                break
            elseif k === K_IF
                then = regions.entry[block_for_inst(frame.cfg, i + 1)] !== nothing
                other = regions.entry[block_for_inst(frame.cfg, first(regionrows(b, last(UnifiedIR.regions(b, i)))))] !== nothing
                then == other || !has_flag(ir.flag[i], IR_FLAG_NOTHROW) || UnifiedIR.putregion!(p, i, then ? 1 : 2)
            elseif k === K_TRY && length(UnifiedIR.regions(b, i)) == 2
                handler = first(regionrows(b, last(UnifiedIR.regions(b, i))))
                regions.entry[block_for_inst(frame.cfg, handler)] === nothing && UnifiedIR.drophandler!(p, i)
            end
            facts = i == last(rows) || isempty(regions.after) ? nothing : regions.after[i]
            if facts !== nothing
                known === nothing && (known = Narrowing(optimizer_lattice(interp), p))
                narrow!(known, facts, r, i + 1)
            end
            i += 1
        end
    end
    new, to = UnifiedIR.rebuild(p)
    if !isempty(to) && !isempty(ir.info)
        for i in 1:nrows(b)
            info = ir.info[i]
            info === nothing || to[i] !== NOVALUE || add_edges!(frame.edges, info::CallInfo)
        end
    end
    return checked(new)
end

"Row `i` and what follows it in region `r` goes, and control ends there. Returns the last row of the region."
function droprest!(p::Plan, i::Int, r::Int)
    b = p.ir.body
    while i <= terminator(b, r)
        UnifiedIR.setaction!(p, i, UnifiedIR.DROP)
        i = lastrow(b, i) + 1
    end
    return terminator(b, r)
end

"Is this a statement that gets no value, if its type is `Union{}`, and control goes on?"
hasnovalue(@nospecialize(stmt)) =
    isa(stmt, UpsilonNode) || isa(stmt, PhiCNode) || isa(stmt, PhiNode) || isexpr(stmt, :the_exception)

"""
    finish_regions!(interp, frame::InferenceState)

Called first in `finishinfer!`, and for a frame without `regions` it does nothing. Puts the inferred body into `regions.inferred`,
where the optimizer takes it, and back into the goto form in `frame`: `src`, `cfg`, `ssavaluetypes`, `ssaflags`, `stmt_info`,
`handler_info`, `ssavalue_uses` and `bb_states` then describe the same new code, whose only slots are the arguments. So
everything behind this point, and every reader of `code_typed` without the optimizer, is as for the other engine.
"""
function finish_regions!(interp::AbstractInterpreter, frame::InferenceState)
    regions = frame.regions
    regions === nothing && return nothing
    ir = inferred_ir(interp, frame)
    x = UnifiedIR.layout(ir, false)
    src = UnifiedIR.export_codeinfo(x, frame.src)
    code = src.code
    n = length(code)
    types = src.ssavaluetypes::Vector{Any}
    infos = Vector{CallInfo}(undef, n)
    for s in 1:n
        # Whoever reads such code takes type `Union{}` for a call that does not return. A jump, or a value that is never there, is none.
        stmt = code[s]
        (isterminator(stmt) || types[s] === Bottom && hasnovalue(stmt)) && (types[s] = Any)
        row = s <= length(x.row) ? Int(x.row[s]) : 0 # 0 if it is for no row; the layout has rows of its own, too
        info = 1 <= row <= length(ir.info) ? ir.info[row] : nothing
        infos[s] = info === nothing ? NoCallInfo() : info::CallInfo
    end
    # A row that was limited may have no statement, but whoever decides whether the result can be kept has to know of all causes.
    causes = nothing
    for i in 1:length(frame.ssavaluetypes)
        typ = frame.ssavaluetypes[i]
        isa(typ, LimitedAccuracy) || continue
        causes = causes === nothing ? copy(typ.causes) : union!(causes, typ.causes)
    end
    causes === nothing || (types[1] = LimitedAccuracy(ignorelimited(types[1]), causes))
    for i in 1:nrows(ir.body)
        # The caller sees from `types` whether the result is limited. If it is, the optimizer gets nothing.
        ir.type[i] = ignorelimited(ir.type[i])
    end
    regions.inferred = ir
    frame.src = src
    frame.cfg = compute_basic_blocks(code)
    frame.ssavaluetypes = types
    frame.ssaflags = src.ssaflags
    frame.stmt_info = infos
    frame.handler_info = ComputeTryCatch{TryCatchFrame}()(code)
    frame.ssavalue_uses = find_ssavalue_uses(code, n)
    # Control gets to every block, and no variable changes.
    nslots = length(frame.slottypes)
    state = BBEntryState(VarState[VarState(ignorelimited(typ), 0, false) for typ in frame.slottypes], zeros(Int, nslots))
    frame.bb_states = Union{Nothing,BBEntryState}[state for _ in 1:length(frame.cfg.blocks)]
    return nothing
end
