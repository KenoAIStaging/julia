# This file is a part of Julia. License is MIT: https://julialang.org/license

"""
    onstatements(estate, row) -> EscapeState

The result of escape analysis on a body of `UnifiedIR` as if it were one on the exported code: `row[s]` is the row that
statement `s` was made for, as in `UnifiedIR.layout`. What rows without a statement say about others is kept: their aliases are aliases.
Nothing is said of the statements for rows that only the layout added.
"""
function onstatements(estate::EA.EscapeState, row::Vector{Int32})
    nargs, n = estate.nargs, length(row)
    new = EA.EscapeState(nargs, n)
    statements = [Int[] for _ in 1:length(estate.escapes)]
    for s in 1:n
        1 <= row[s] <= length(statements) && push!(statements[row[s]], s)
    end
    places(x::BitSet) = (y = BitSet(); foreach(i -> i <= 0 ? push!(y, i) : union!(y, statements[i]), x); y)
    function fields(info)
        moved(xs) = (y = EA.AInfo(); foreach(u -> foreach(s -> push!(y, typeof(u)(s)), statements[u.idx]), xs); y)
        info isa EA.IndexableFields && return EA.IndexableFields(EA.AInfo[moved(xs) for xs in info.infos])
        info isa EA.Unindexable && return EA.Unindexable(moved(info.info))
        return info
    end
    numbers(i) = i <= nargs ? Int[i] : nargs .+ statements[i] # of the row, in `new`
    for i in 1:length(estate.escapes)
        x = EA.escapeinfo(i, estate)
        y = x === EA.⊤ ? x : EA.EscapeInfo(x.Analyzed, x.ReturnEscape, x.ThrownEscape === EA.TOP_THROWN_ESCAPE ? x.ThrownEscape :
            places(x.ThrownEscape), fields(x.AliasInfo), x.Liveness === EA.TOP_LIVENESS ? x.Liveness : places(x.Liveness))
        set = EA.getaliases(i, estate)
        js = set === nothing ? numbers(i) : reduce(vcat, map(numbers, set))
        for j in js
            EA.propagate_alias_change!(new, EA.AliasChange(first(js), j))
        end
        isempty(js) || (new.escapes[EA.find_root!(new.aliasset, first(js))] = y)
    end
    return new
end

"The other way: the result of the analysis of the exported code in terms of the `n` rows."
function onrows(estate::EA.EscapeState, row::Vector{Int32}, n::Int)
    nargs = estate.nargs
    new = EA.EscapeState(nargs, n - nargs)
    # 0 for a statement that stands for none of them
    number(i) = i <= nargs ? i : row[i-nargs] > n ? 0 : Int(row[i-nargs])
    places(x::BitSet) = (y = BitSet(); foreach(s -> s <= 0 ? push!(y, s) : number(nargs + s) == 0 || push!(y, number(nargs + s)), x); y)
    for i in 1:length(estate.escapes)
        j = number(i)
        j == 0 && continue
        x = EA.escapeinfo(i, estate)
        info = x.AliasInfo isa Bool ? x.AliasInfo : EA.Unindexable()
        y = x === EA.⊤ ? x : EA.EscapeInfo(x.Analyzed, x.ReturnEscape, x.ThrownEscape === EA.TOP_THROWN_ESCAPE ? x.ThrownEscape :
            places(x.ThrownEscape), info, x.Liveness === EA.TOP_LIVENESS ? x.Liveness : places(x.Liveness))
        first_ = findfirst(k -> number(k) != 0 && EA.isaliased(k, i, estate), 1:i)
        EA.propagate_alias_change!(new, EA.AliasChange(number(first_), j))
        new.escapes[EA.find_root!(new.aliasset, j)] = y
    end
    return new
end
