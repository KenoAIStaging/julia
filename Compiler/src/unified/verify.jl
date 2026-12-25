# This file is a part of Julia. License is MIT: https://julialang.org/license

"What is wrong with row `row` (0: the body as a whole). `number` says which operand, region or row is meant."
struct Problem
    row::Int
    message::String
    number::Int
end

"""
    verify(ir)::Vector{Problem}

Check everything that can be said of `ir` without running it; empty means that it is valid. The
tables may be damaged in any way. Rules that few bodies need (unordered regions, activations of
their own, tokens, extra columns) are checked only if the others hold.
"""
function verify(ir::IR)
    errors = Problem[]
    b = ir.body
    n = nrows(b)
    if !(length(ir.type) == length(ir.flag) == n && (isempty(ir.info) || length(ir.info) == n))
        push!(errors, Problem(0, "a column has the wrong length", 0))
    end
    special = verify_body!(errors, b)
    if isempty(errors)
        special && verify_special!(errors, b)
        isempty(ir.columns) || verify_columns!(errors, ir)
    end
    return errors
end

const NOTEXITED = Int32(-1)

# One pass with a stack of open regions. Returns whether `verify_special!` has something to do.
function verify_body!(errors::Vector{Problem}, b::Body)
    stmts = b.stmts
    regions = b.regions
    n = length(stmts)
    nr = length(regions)
    if nr == 0 || !(regions[1].owner == 0 && regions[1].parent == 0 && regions[1].first == 1 && regions[1].last == n) || n == 0
        push!(errors, Problem(0, "region 1 is not the whole body", 1))
        return false
    end
    special = false
    for r in 1:nr
        isunordered(regions[r]) && (special = true)
    end
    special === b.unordered || push!(errors, Problem(0, "`unordered` does not say whether a region is marked", 0))
    isopen = zeros(Bool, nr)               # is the region on the stack?
    isinside = zeros(Bool, n)              # is a region of this operation on the stack?
    exits = fill!(Vector{Int32}(undef, n), NOTEXITED) # number of values that the exits of an operation carry
    stack = Int32[1]
    isopen[1] = true
    nopened = 1
    closed = 0              # the operation whose regions ended just before this row, or before its `out` rows
    nouts = 0               # `out` rows since then
    nseen = 0               # `param` rows of the innermost region so far, or -1 if it has other rows
    terminated = false      # was the last row a terminator?
    i = 0
    while i < n
        i += 1
        s = stmts[i]
        r = Int(stack[end])
        if !(1 <= s.kind.id <= length(KINDS))
            push!(errors, Problem(i, "unknown kind", s.kind.id))
            return false
        end
        k = s.kind
        inf = kindinfo(k)
        s.region == r || push!(errors, Problem(i, "is not marked as a row of the region it is in", r))
        terminated && push!(errors, Problem(i, "comes after the terminator of its region", 0))
        # binders
        if k === K_OUT
            if closed == 0
                push!(errors, Problem(i, "`out` does not follow the regions of an operation", 0))
            else
                nouts += 1
            end
        elseif closed != 0
            verify_outs!(errors, b, r, closed, nouts, Int(exits[closed]), k)
            closed = 0
        end
        if k === K_PARAM
            if nseen < 0
                push!(errors, Problem(i, "`param` is not at the start of its region", 0))
            else
                nseen += 1
            end
        elseif nseen >= 0
            nseen == nparams(regions[r]) || push!(errors, Problem(i, "the region has another number of parameters than it says", nseen))
            nseen = -1
        end
        # operands
        if !(s.noperands >= 0 && s.offset >= 0 && Int(s.offset) + Int(s.noperands) <= length(b.operands))
            push!(errors, Problem(i, "the operands are not in the table", 0))
            return false
        end
        if !(inf.minoperands <= s.noperands <= inf.maxoperands)
            push!(errors, Problem(i, "has a wrong number of operands", s.noperands))
        end
        for j in 1:Int(s.noperands)
            message = verify_operand(b, i, k, b.operands[s.offset+j], isopen)
            message === nothing || push!(errors, Problem(i, message, j))
        end
        # aux
        if inf.aux === AUX_LITERAL
            if !(1 <= s.aux <= length(b.literals))
                push!(errors, Problem(i, "`aux` is not a literal", s.aux))
            elseif inf.auxtype !== Any && !isa(b.literals[s.aux], inf.auxtype)
                push!(errors, Problem(i, "`aux` is a literal of the wrong type", s.aux))
            elseif k === K_FOREIGNCALL || k === K_FOREIGNGLOBAL || k === K_CFUNCTION || k === K_EXPR
                ex = b.literals[s.aux]
                if isa(ex, Expr) && countholes(ex) > s.noperands
                    push!(errors, Problem(i, "has fewer operands than its `aux` has places for them", s.noperands))
                end
            end
        elseif inf.aux === AUX_NUMBER
            if k === K_BOUNDSCHECK ? !(BOUNDSCHECK_OFF <= s.aux <= BOUNDSCHECK_INHERITED) : s.aux < 1
                push!(errors, Problem(i, "`aux` is out of range", s.aux))
            end
        elseif inf.aux === AUX_ROW || inf.aux === AUX_REGION
            verify_target!(errors, b, i, s, isopen, isinside, exits)
        elseif s.aux != 0
            push!(errors, Problem(i, "`aux` has no meaning here", s.aux))
        end
        # regions
        special |= inf.activation || k === K_GC_PRESERVE_BEGIN || k === K_GC_PRESERVE_END
        if inf.maxregions !== Int32(0)
            q = i < n ? Int(stmts[i+1].region) : 0
            if !(1 < q <= nr && regions[q].owner == i && regions[q-1].owner != i)
                push!(errors, Problem(i, "the next row is not in its first region", 0))
                return false
            end
            verify_regions!(errors, b, i, s, inf, q)
            isinside[i] = true
            enter!(errors, b, q, r, i + 1, isopen, stack) || return false
            nopened += 1
            nseen = 0
            continue
        end
        terminated = inf.terminator
        # close the regions that end here, and enter the next one of the same operation
        while regions[stack[end]].last == i
            r = Int(pop!(stack))
            isopen[r] = false
            terminated || push!(errors, Problem(i, "the last row of the region is not a terminator", r))
            if closed != 0 # the region ends with the regions or the `out` rows of an operation
                verify_outs!(errors, b, r, closed, nouts, Int(exits[closed]), K_NOP)
                closed = 0
            end
            nseen = -1
            X = Int(regions[r].owner)
            if X == 0
                break # this is the last row: a region never ends after the one around it
            elseif r < nr && regions[r+1].owner == X
                enter!(errors, b, r + 1, Int(stack[end]), i + 1, isopen, stack) || return false
                nopened += 1
                nseen = 0
                terminated = false
                break
            end
            isinside[X] = false
            terminated = false
            closed = X
            nouts = 0
        end
    end
    nopened == nr || push!(errors, Problem(0, "there are regions that no operation owns", nr - nopened))
    return special
end

# Region `r` of an operation in region `up` starts at row `i`.
function enter!(errors::Vector{Problem}, b::Body, r::Int, up::Int, i::Int, isopen::Vector{Bool}, stack::Vector{Int32})
    q = b.regions[r]
    if !(q.parent == up && q.parent < r && !isopen[r] && q.first == i && i <= q.last <= b.regions[up].last)
        push!(errors, Problem(i, "the region that should start here does not fit its place", r))
        return false
    end
    isopen[r] = true
    push!(stack, r % Int32)
    return true
end

# Returns a message, or `nothing`.
function verify_operand(b::Body, i::Int, k::Kind, x::Operand, isopen::Vector{Bool})
    if isrow(x)
        d = rowof(x)
        1 <= d <= length(b.stmts) || return "operand is not a row"
        def = b.stmts[d]
        1 <= def.kind.id <= length(KINDS) || return "operand is not a row"
        hasvalue(def.kind) || return "operand is a row without a value"
        q = def.region
        1 <= q <= length(b.regions) || return "operand is a row in no region"
        d < i || isunordered(b.regions[q]) || return "operand is not an earlier row"
        # In the order of the rows, all regions around `i` are open now, and no others.
        isopen[q] || return "operand is not visible here"
    elseif isliteral(x)
        1 <= index30(x) <= length(b.literals) || return "operand is not a literal"
    elseif isglobal(x)
        1 <= index30(x) <= length(b.literals) || return "operand is not a literal"
        isa(b.literals[index30(x)], AnyBinding) || return "operand is not a global"
    elseif x === UNDEF
        k === K_EXIT || k === K_CONTINUE || k === K_ANYLOOP || k === K_TRY || k === K_STASH ||
            return "`undef` is no operand here"
    elseif iscolumn(x)
        k === K_STASH || return "the number of a column is no operand here"
    elseif issparam(x)
        sparamof(x) >= 1 || return "operand is not a static parameter"
    else
        return "operand is not a value"
    end
    return nothing
end

# The operation that a terminator or `stash` names must be around it, and take its values.
function verify_target!(errors::Vector{Problem}, b::Body, i::Int, s::Stmt, isopen::Vector{Bool},
                        isinside::Vector{Bool}, exits::Vector{Int32})
    X = Int(s.aux)
    if s.kind === K_CONTINUE
        if !(1 <= X <= length(b.regions))
            push!(errors, Problem(i, "the target is not a region", X))
            return
        end
        X = Int(b.regions[X].owner)
    end
    if !(1 <= X < i && isinside[X])
        push!(errors, Problem(i, "the target is not around it", X))
        return
    end
    k = b.stmts[X].kind
    if s.kind === K_EXIT
        if isactivation(k)
            push!(errors, Problem(i, "`exit` to an operation whose regions are activations of their own", X))
        elseif exits[X] === NOTEXITED
            exits[X] = s.noperands
        elseif exits[X] !== s.noperands
            push!(errors, Problem(i, "carries another number of values than an earlier `exit` of the same operation", X))
        end
    elseif s.kind === K_CONTINUE
        if k !== K_ANYLOOP
            push!(errors, Problem(i, "`continue` to an operation that is not a `loop`", X))
        elseif nparams(b.regions[s.aux]) != s.noperands
            push!(errors, Problem(i, "carries another number of values than the region has parameters", s.aux))
        end
    else
        # `X` was entered, so the region of the next row is its first
        body = b.stmts[X+1].region
        if k !== K_TRY
            push!(errors, Problem(i, "`stash` to an operation that is not a `try`", X))
        elseif !isopen[body]
            push!(errors, Problem(i, "`stash` is not in the body of its `try`", X))
        elseif !(body < length(b.regions) && b.regions[body+1].owner == X)
            push!(errors, Problem(i, "`stash` to a `try` without a handler", X))
        else
            verify_pairs!(errors, b, i, s, nparams(b.regions[body+1]) - 1)
        end
    end
    return
end

# The operands of a `stash` to a `try` with `n` columns: each has a column before it, and these increase.
function verify_pairs!(errors::Vector{Problem}, b::Body, i::Int, s::Stmt, n::Int)
    isodd(s.noperands) && push!(errors, Problem(i, "has a column without a value, or a value without a column", s.noperands))
    last = 0
    for j in 1:Int(s.noperands)
        x = b.operands[s.offset+j]
        if iscolumn(x) !== isodd(j)
            push!(errors, Problem(i, "expected a pair of a column and a value", j))
            return
        elseif isodd(j)
            c = columnof(x)
            if !(last < c <= n)
                push!(errors, Problem(i, last < c ? "the `try` has no such column" : "the columns do not increase", j))
            end
            last = c
        end
    end
    return
end

# Number, parameters and marks of the regions of operation `i`, the first of which is `r`.
function verify_regions!(errors::Vector{Problem}, b::Body, i::Int, s::Stmt, inf::KindInfo, r::Int)
    regions = b.regions
    count = 0
    while r + count <= length(regions) && regions[r+count].owner == i
        q = regions[r+count]
        count += 1
        np = nparams(q)
        ok = true
        if s.kind === K_BLOCK || s.kind === K_IF
            ok = np == 0
        elseif s.kind === K_ANYLOOP
            ok = count > 1 || np == s.noperands
            isunordered(q) && push!(errors, Problem(i, "the region of a `loop` is unordered", count))
        elseif s.kind === K_TRY
            ok = np == (count == 1 ? 0 : Int(s.noperands))
        end
        ok || push!(errors, Problem(i, "a region has the wrong number of parameters", count))
    end
    if !(inf.minregions <= count <= inf.maxregions)
        push!(errors, Problem(i, "has a wrong number of regions", count))
    end
    if s.kind === K_TRY && count == 1 && s.noperands != 1
        push!(errors, Problem(i, "has state, but no handler", 0))
    end
    return
end

# The `out` rows of operation `X` in region `r` have ended, with a row of kind `next`.
function verify_outs!(errors::Vector{Problem}, b::Body, r::Int, X::Int, nouts::Int, nvalues::Int, next::Kind)
    isactivation(b.stmts[X].kind) && return # sets them itself
    if nvalues != NOTEXITED
        nouts == nvalues || push!(errors, Problem(X, "has another number of `out` rows than its exits carry values", nouts))
    elseif !isunordered(b.regions[r])
        nouts == 0 || push!(errors, Problem(X, "has `out` rows, but is never exited", nouts))
        next === K_UNREACHABLE || push!(errors, Problem(X, "is never exited, but not followed by `unreachable`", 0))
    end
    return
end

##############################################
# unordered regions, activations, and tokens #
##############################################

# From here on, the tables are known to be sound.
function verify_special!(errors::Vector{Problem}, b::Body)
    nr = length(b.regions)
    # For each region, the innermost one at or around it that is the start of an activation, and
    # that is unordered (0: none). Numbers grow inwards, so to find whether there is one between
    # a region and one around it, compare.
    activation = Vector{Int32}(undef, nr)
    unordered = Vector{Int32}(undef, nr)
    for r in 1:nr
        up = parent(b, r)
        activation[r] = r == 1 || isactivation(kind(b, owner(b, r))) ? r % Int32 : activation[up]
        unordered[r] = isunordered(b, r) ? r % Int32 : r == 1 ? Int32(0) : unordered[up]
    end
    hastokens = false
    for i in 1:nrows(b)
        k = kind(b, i)
        r = regionof(b, i)
        ispositional(k) && isunordered(b, r) &&
            push!(errors, Problem(i, "means something by its place, but is in an unordered region", r))
        if k === K_EXIT || k === K_CONTINUE || k === K_STASH
            X = target(b, i)
            q = regionof(b, X)
            if activation[r] != activation[q]
                push!(errors, Problem(i, "the target is outside of the activation", X))
            elseif k === K_STASH ? unordered[r] > q : (up = parent(b, r); up != 0 && unordered[up] > q)
                push!(errors, Problem(i, "crosses the boundary of an unordered region", X))
            end
        elseif k === K_RETURN
            r == activation[r] || unordered[parent(b, r)] < activation[r] ||
                push!(errors, Problem(i, "crosses the boundary of an unordered region", 0))
        elseif k === K_UNREACHABLE
            isunordered(b, r) && push!(errors, Problem(i, "ends an unordered region", r))
        elseif k === K_GC_PRESERVE_BEGIN || k === K_GC_PRESERVE_END
            hastokens = true
        end
    end
    hastokens && verify_tokens!(errors, b, activation, unordered)
    return
end

# The value of a `gc_preserve_begin` is a token. It ends in a `gc_preserve_end`, and otherwise
# goes only through an `exit`, if all exits of the operation carry the same one.
function verify_tokens!(errors::Vector{Problem}, b::Body, activation::Vector{Int32}, unordered::Vector{Int32})
    n = nrows(b)
    token = zeros(Int32, n) # the `gc_preserve_begin` whose token is the value of the row, 0: no token
    joined = zeros(Bool, n) # has an exit fed this `out` row?
    for i in 1:n
        k = kind(b, i)
        r = regionof(b, i)
        k === K_GC_PRESERVE_BEGIN && (token[i] = i % Int32)
        for j in 1:noperands(b, i)
            x = operand(b, i, j)
            # A later row stands in an unordered region, and there no value is a token.
            t = isrow(x) ? token[rowof(x)] : Int32(0)
            if t != 0 && activation[r] != activation[regionof(b, rowof(x))]
                push!(errors, Problem(i, "uses a token of another activation", j))
            end
            if k === K_EXIT
                X = target(b, i)
                o = lastrow(b, X) + j
                if t != 0 && isunordered(b, regionof(b, X))
                    push!(errors, Problem(i, "carries a token into an unordered region", j))
                elseif !joined[o]
                    joined[o] = true
                    token[o] = t
                elseif token[o] != t
                    push!(errors, Problem(i, "carries another token than an earlier `exit`, or none", j))
                end
            elseif k === K_GC_PRESERVE_END
                if t == 0
                    push!(errors, Problem(i, "operand is not a token", j))
                elseif unordered[r] > regionof(b, rowof(x))
                    push!(errors, Problem(i, "ends a preserve that began outside of an unordered region", j))
                end
            elseif t != 0
                push!(errors, Problem(i, "a token is no operand here", j))
            end
        end
    end
    return
end

function verify_columns!(errors::Vector{Problem}, ir::IR)
    b = ir.body
    for c in ir.columns
        if length(c.values) != nrows(b)
            push!(errors, Problem(0, "an extra column has the wrong length", 0))
            continue
        end
        c.remap === nothing && continue
        for i in 1:nrows(b)
            columnrows(c, i) do d::Int
                if !(1 <= d <= nrows(b) && hasvalue(kind(b, d)))
                    push!(errors, Problem(i, "an extra column names a row without a value", d))
                elseif c.uses && !isvisible(b, d, i)
                    push!(errors, Problem(i, "an extra column uses a row that is not visible", d))
                end
            end
        end
    end
    return
end
