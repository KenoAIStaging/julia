# This file is a part of Julia. License is MIT: https://julialang.org/license

# Inference on `UnifiedIR`: what a method and a frame have to hold. This is loaded before `InferenceState`.
# A row of the body stands for a statement, a segment for a basic block, and an argument is the slot and the row
# with its number, so what an `InferenceState` has for lowered code (`currpc`, `ip`, `cfg`, `ssavaluetypes`, `stmt_info`,
# `cycle_backedges`, ...) keeps its meaning.

"""
    Fact

"In this place, the value of row `row` has type `typ`", and the facts before it. A list never changes, so states share
their tails. It is mutable only so that `===` compares objects: for immutable ones it would compare whole lists.
`depth` is the length of the list.
"""
mutable struct Fact
    const row::Int
    const typ::Any
    const next::Union{Fact,Nothing}
    const depth::Int
    Fact(row::Int, @nospecialize(typ), next::Union{Fact,Nothing}) =
        new(row, typ, next, next === nothing ? 1 : next.depth + 1)
end

"""
What all environments of a frame share. `types` is `ssavaluetypes` of the frame and `same` that of its `RegionState`. `known` says whether
there has been a fact about a row: most rows never have one, and then nobody looks for it. `place` is for a search in many facts
at once, which leaves only zeros in it.
"""
mutable struct RowTables
    const types::Vector{Any}
    const same::Vector{Int32}
    const known::Vector{Bool}
    const place::Vector{Int32}
end

"""
    Environment(facts, rows)

What is known in one place: the types of all rows and, for some of them, a fact. An absent fact means that nothing is
known, not that the type is known: the type of the row can still grow. It is a `VarTable`, whose slot `i` is row `i`;
a row has one definition, so `ssadef` is always 0. All environments of a frame share `rows`, so the types in it are always
up to date.
"""
struct Environment
    facts::Union{Fact,Nothing}
    rows::RowTables
end

"The fact about row `row` that counts, which is the last one, or `nothing`."
function findfact(env::Environment, row::Int)
    env.rows.known[row] || return nothing
    f = env.facts
    while f !== nothing
        f.row == row && return f
        f = f.next
    end
    return nothing
end

function getindex(env::Environment, row::Int)
    f = findfact(env, row)
    (; types, same) = env.rows
    typ = f === nothing ? types[row] : f.typ
    if same[row] > 0
        f = findfact(env, Int(same[row]))
        if f !== nothing
            # what holds for the source holds here, but the binder can know more: from the edges on which it came
            known = f.typ
            ⊑(fallback_lattice, widenslotwrapper(ignorelimited(known)), widenslotwrapper(ignorelimited(typ))) && (typ = known)
        end
    end
    return VarState(typ === NOT_FOUND ? Bottom : typ, #=ssadef=# 0, #=undef=# false)
end

"The same, and row `row` has type `typ`. Record the outcome of a test even if it is not news."
function withfact(env::Environment, row::Int, @nospecialize(typ))
    env.rows.known[row] = true
    return Environment(Fact(row, typ, env.facts), env.rows)
end

"""
    StashNode(row, a, b)

What the handler of a `try` can get: value `a` of the `stash` in row `row`, or of the `try` itself, which is for column `b`. With `row == 0`
it is all that the nodes `a` and `b` say, where 0 is no node. With `row < 0` it is what node `a` says, as soon as the `exit` in row `-row` is
reached; `b` is another node of this kind for the same row, or 0.
"""
struct StashNode
    row::Int32
    a::Int32
    b::Int32
end

"""
    StashStates

Which `stash` can be current where: the result of one walk over the body, `stashstates`. If row `i` can throw, node `at[i]` says what
the handler of the innermost `try` around it can get from there. Places share what they have in common, and nodes make a cycle where a
loop does. If row `i` is a `stash`, its values have the nodes from `at[i]` on, those of the `j`-th `try` from `start[j]` on. If it is an `exit`,
`at[i]` is the first node that waits for it.
"""
struct StashStates
    nodes::Vector{StashNode}
    at::Vector{Int32}
    start::Vector{Int32}
end

"""
    Variables

The lowered code that a `Source` was made of, with all its variables, and which rows stand for its statements: what
`finish_variables!` needs to show what was inferred in that code.
"""
struct Variables
    src::CodeInfo
    trace::UnifiedIR.Trace
end

"""
    Source

The code of a method for inference: nothing in it depends on the world or on the types of a call. Several frames read it
at the same time, and nobody changes it.
"""
struct Source
    ir::UnifiedIR.IR       # all types are `Any`; row `i <= nargs` is argument `i`
    src::CodeInfo          # one statement, flag and location per row, one slot per argument; see `rowstatement`
    cfg::CFG               # the segments, see `segments`
    uses::SSAUses          # the rows that name a row as an operand
    assigned::Vector{Bool} # is the row a call whose value a variable gets?
    needed::Vector{Int32}  # up to which row the value of a row is needed, see `lastneeds`
    longer::Vector{Int32}  # for each entry of `uses.data`, see `longerneeds`
    trys::Vector{Int}      # the `try`s with their number in `HandlerInfo.handlers`
    handler_at::Vector{Tuple{Int,Int}} # for each row, as in `HandlerInfo`
    stashes::StashStates
    turn::Vector{Int32}    # for each segment its place in the order in which they are visited, see `visitorder`
    segment::Vector{Int32} # the inverse
    variables::Union{Nothing,Variables} # only for interpreters with `showsvariables`, and for readers
end

"""
    Readers(n)

For each of `n` rows, the turns of the segments to visit again when its type changes, beyond those that `Source.uses` tells: the row
is no operand there. The turns for row `i` are a list that starts at `first[i]`, 0 for none.
"""
struct Readers
    first::Vector{Int32}
    next::Vector{Int32}
    turn::Vector{Int32}
end
Readers(n::Int) = Readers(zeros(Int32, n), Int32[], Int32[])

"""
Visit the segment with turn `turn` again when row `row` changes. A segment that comes back to a row after others have read it stands in the
list twice, which does no harm. To look for it there would make the time quadratic for a row that many segments read.
"""
function addreader!(x::Readers, row::Int, turn::Int32)
    k = Int(x.first[row])
    k != 0 && x.turn[k] == turn && return nothing
    push!(x.next, x.first[row])
    push!(x.turn, turn)
    x.first[row] = length(x.turn) % Int32
    return nothing
end

"""
    RegionState

What a frame has instead of `bb_states` if its code is a `Source`. `entry[s]` is what is known where segment `s` starts,
`nothing` if control does not get there. If `same[i] > 0`, row `i` is a parameter or `out` row, and each edge that is taken
brings it the value of row `same[i]`, which stands before the operation; -1 if there are different values, 0 if that is not
known. Who uses `same[i]` is a reader of row `i`. `shown[k]`: the handler gets all that node `k` of `source.stashes` says. `stashed[k]` is what was known where the
`stash` of that node was visited last.
A frame that waits for a call has in `env` and `saw_latestworld` what is known at `currpc`; the future is in the `CurrentState`
that `typeinf_local` returns. When the frame has ended and its `src` is code again, `rows` has for each statement of that
the row that it stands for and that in `inferred`, 0 for none: see `source_row` and `set_stmt_info!`. `variables` are those of `source` if `src`
is to be the lowered code then. A `Source` can also have them because somebody else has asked.
"""
mutable struct RegionState
    const source::Source
    const entry::Vector{Union{Environment,Nothing}}
    const readers::Readers
    const same::Vector{Int32}
    const shown::Vector{Bool}
    const stashed::Vector{Union{Fact,Nothing}}
    env::Environment
    saw_latestworld::Bool
    after::Vector{Union{Fact,Nothing}} # for each row, what is known behind it if it has brought a fact; empty if no row has
    inferred::Union{Nothing,UnifiedIR.IR} # the body for the optimizer, if it was made when the frame ended
    rows::Union{Nothing,Vector{NTuple{2,Int32}}}
    variables::Union{Nothing,Variables}
end
function RegionState(source::Source, types::Vector{Any})
    same = zeros(Int32, length(types))
    n = length(types)
    env = Environment(nothing, RowTables(types, same, zeros(Bool, n), zeros(Int32, n)))
    entry = Union{Environment,Nothing}[nothing for _ = 1:length(source.cfg.blocks)]
    entry[1] = env
    nodes = length(source.stashes.nodes)
    stashed = Union{Fact,Nothing}[nothing for _ = 1:nodes]
    return RegionState(source, entry, Readers(n), same, zeros(Bool, nodes), stashed, env, false, Union{Fact,Nothing}[], nothing, nothing, nothing)
end

"""
    isassignedrow(regions::Union{Nothing,RegionState}, row::Int)::Bool

Is row `row` a call whose value a variable gets? Then its type matters, even if no row uses it because nobody reads the variable:
`call_result_unused` is to say the same as for the lowered code, since a call that recurs and is unused gets the type `Any` at once, and
then what follows it is inferred, even if it is never reached.
"""
isassignedrow(regions::Union{Nothing,RegionState}, row::Int) = regions !== nothing && regions.source.assigned[row]
