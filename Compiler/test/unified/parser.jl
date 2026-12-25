# This file is a part of Julia. License is MIT: https://julialang.org/license

# Reading the printed form (`Compiler/src/unified/show.jl`): what the printer writes, and what a
# person writes for a test. A test of a pass is "this text in, that text out":
#
#     ir = parse_ir("""
#         func(%x::Int, %y::Int) {
#           %z = call @Base.add_int(%x, %y)::Int
#           return %z
#         }""")
#     @test difference(pass!(ir), parse_ir("...")) === nothing
#
# A person has more freedom than the printer:
#
# - A name is any word, `%x` or `^loop`. A number is a name too, so rows can be added and deleted
#   without counting again. A row whose value or operation nobody names needs no name.
# - A type that is left out is `Any`.
# - `exit`, `continue` and `stash` without a target mean the innermost operation, `loop` (its first
#   region) and `try`.
# - `#` starts a comment; empty lines and the width of the indentation mean nothing.
#
# Literals, types, names of globals without a module, and the values of `flag` and of extra
# columns are Julia code, evaluated in the module `mod`. `&n` is the object `objects[n]`. If a
# column has a `remap`, `%x` in its values is an operand.

struct TextError <: Exception
    line::Int
    message::String
end
Base.showerror(io::IO, e::TextError) = print(io, "line ", e.line, ": ", e.message)

mutable struct TextRow
    const line::Int
    const kind::Kind
    const name::String          # of its value, or of the operation; empty if it has none
    const rest::String          # what stands between the kind and the type
    const type::String
    const attributes::String
    const unordered::Vector{Bool} # one mark for each region
end

const KINDNAMES = Dict(String(kindinfo(k).name) => k for k in (Kind(UInt8(i)) for i in eachindex(KINDS)) if k !== K_EXTOP)

# For each byte, how many brackets are open around it. A bracket itself counts as outside, and what
# is in a string or character as deep inside.
function depths(s::String, line::Int)
    d = zeros(Int, ncodeunits(s))
    depth = 0
    i = firstindex(s)
    while i <= ncodeunits(s)
        c = s[i]
        if c == '"' || c == '\'' && !(i > 1 && (isletter(s[prevind(s, i)]) || s[prevind(s, i)] in ")]}_'"))
            stop = nextind(s, i)
            while stop <= ncodeunits(s) && s[stop] != c
                stop = nextind(s, s[stop] == '\\' ? nextind(s, stop) : stop)
            end
            stop <= ncodeunits(s) || throw(TextError(line, "a quote is not closed"))
            d[i:stop] .= typemax(Int)
            i = stop
        else
            c in ")]}" && (depth -= 1)
            depth < 0 && throw(TextError(line, "a bracket is closed that was not opened"))
            d[i:nextind(s, i)-1] .= depth
            c in "([{" && (depth += 1)
        end
        i = nextind(s, i)
    end
    return d
end
# Where `what` stands outside of all brackets and strings, or `nothing`.
function findoutside(what::String, s::String, line::Int)
    d = depths(s, line)
    k = 0
    while (r = findnext(what, s, k + 1)) !== nothing
        d[first(r)] == 0 && return r
        k = first(r)
    end
    return nothing
end
function splitlist(s::String, line::Int)
    parts = String[]
    while (r = findoutside(",", s, line)) !== nothing
        push!(parts, strip(s[1:first(r)-1]))
        s = s[last(r)+1:end]
    end
    isempty(strip(s)) || push!(parts, strip(s))
    return parts
end
# "head(a, b)" is the head and the list, which is `nothing` if there are no parentheses at the end.
function splitoperands(s::String, line::Int)
    endswith(s, ")") || return s, nothing
    d = depths(s, line)
    k = findlast(i -> d[i] == 0 && codeunit(s, i) == UInt8('('), eachindex(d))
    return String(strip(s[1:k-1])), splitlist(s[k+1:end-1], line)
end
# "%x::T  [attributes]", also for a whole statement in place of `%x`.
function splitattributes(s::String, line::Int)
    attributes = type = ""
    if endswith(s, "]")
        d = depths(s, line)
        k = findlast(i -> d[i] == 0 && codeunit(s, i) == UInt8('['), eachindex(d))
        if k > 1 && s[prevind(s, k)] == ' ' && occursin(r"^\w+=[^=]", s[k+1:end])
            attributes = s[k+1:end-1]
            s = String(rstrip(s[1:k-1]))
        end
    end
    r = findoutside("::", s, line)
    if r !== nothing
        type = String(strip(s[last(r)+1:end]))
        isempty(type) && throw(TextError(line, "a type is missing"))
        s = String(rstrip(s[1:first(r)-1]))
    end
    return s, type, attributes
end
function uncomment(s::String, line::Int)
    '#' in s || return s
    # the comment may hold any brackets and quotes, so look at the text before each candidate
    for k in findall('#', s)
        head = s[1:prevind(s, k)]
        closed = try depths(head, line); true catch e; e isa TextError ? false : rethrow() end
        closed && return head
    end
    return s
end

function textrow(s::String, line::Int, nregions::Vector{Bool})
    s, type, attributes = splitattributes(s, line)
    m = match(r"^(?:%(\w+) = )?(\w+)\s*(.*)$"s, s)
    m === nothing && throw(TextError(line, "not a statement"))
    k = get(KINDNAMES, m[2], nothing)
    k === nothing && throw(TextError(line, "there is no kind `$(m[2])`"))
    k === K_EXT && !isempty(nregions) && (k = K_EXTOP)
    isoperation(k) == isempty(nregions) && throw(TextError(line, "`$(m[2])` with or without regions"))
    name, rest = something(m[1], ""), String(m[3])
    isempty(name) || hasvalue(k) || throw(TextError(line, "`$(m[2])` has no value"))
    if isoperation(k) && (label = match(r"^\^(\w+)\s*(.*)$"s, rest)) !== nothing
        name, rest = label[1], String(label[2])
    end
    return TextRow(line, k, name, rest, type, attributes, nregions)
end
function binders(s::String, line::Int, k::Kind)
    rows = TextRow[]
    # attributes hold commas, and stand behind the last one
    for part in splitlist(s, line)
        head, type, attributes = splitattributes(part, line)
        startswith(head, r"%\w+$") || throw(TextError(line, "`$head` is not a name"))
        push!(rows, TextRow(line, k, head[2:end], "", type, attributes, Bool[]))
    end
    return rows
end

# The rows in their order, and `nothing` where a region ends. All names are known after this.
function textrows(text::String)
    events = Union{TextRow,Nothing}[]
    open = TextRow[]
    header = nothing # is the body unordered?
    ended = false
    for (line, s) in enumerate(split(text, '\n'))
        s = String(strip(uncomment(String(s), line)))
        isempty(s) && continue
        ended && throw(TextError(line, "text after the end"))
        opens = endswith(s, " {")
        unordered = endswith(s, " unordered {")
        opens && (s = String(rstrip(chopsuffix(chopsuffix(s, "{") |> rstrip, "unordered"))))
        if header === nothing
            m = match(r"^func\s*(?:\((.*)\))?$"s, s)
            (m === nothing || !opens) && throw(TextError(line, "expected `func(...) {`"))
            m[1] === nothing || append!(events, binders(String(m[1]), line, K_PARAM))
            header = unordered
        elseif startswith(s, "}")
            push!(events, nothing)
            if !opens
                s == "}" || throw(TextError(line, "text after `}`"))
                isempty(open) ? (ended = true) : pop!(open)
                continue
            end
            isempty(open) && throw(TextError(line, "there is no operation that could go on"))
            k = open[end].kind
            s == (k === K_IF ? "} else" : k === K_TRY ? "} catch" : "} also") ||
                throw(TextError(line, "not the word between regions of `$(kindinfo(k).name)`"))
            push!(open[end].unordered, unordered)
        elseif (m = match(r"^(param|out)\s+(.*)$"s, s)) !== nothing && !opens
            append!(events, binders(String(m[2]), line, KINDNAMES[m[1]]))
        else
            push!(events, textrow(s, line, opens ? [unordered] : Bool[]))
            opens && push!(open, events[end])
        end
    end
    ended || throw(TextError(0, "the text ends before the body"))
    return events, header
end

"""
    parse_ir(text; mod=@__MODULE__, objects=[], columns=Column[], exact=false, check=true) -> IR

The body that `text` describes. `columns` are the extra columns that it has. With `exact`, each
number must be that of its row, as the printer writes them. Unless `check` is `false`, the body
must be valid.
"""
function parse_ir(text::String; mod::Module=@__MODULE__, objects::Vector{Any}=Any[], columns=Column[], exact::Bool=false, check::Bool=true)
    text == "func: no rows\n" && return IR()
    events, unordered = textrows(text)
    ir = IR()
    foreach(c -> addcolumn!(ir, c), columns)
    b = Builder(ir; unordered)

    values, operations = Dict{String,Int}(), Dict{String,Int}()
    n = 0
    for e in events
        e === nothing && continue
        n += 1
        isempty(e.name) && continue
        names = isoperation(e.kind) ? operations : values
        haskey(names, e.name) && throw(TextError(e.line, "`$(e.name)` is the name of two rows"))
        exact && e.name != string(n) && throw(TextError(e.line, "row $n has the number $(e.name)"))
        names[e.name] = n
    end

    regionsof = Dict{Int,UnitRange{Int}}()
    open = Tuple{Int,TextRow,Int}[] # operation, and which of its regions is open
    for e in events
        if e === nothing
            isempty(open) && break
            close!(b)
            X, x, r = pop!(open)
            if r < length(x.unordered)
                open!(b, regionsof[X][r+1]; unordered=x.unordered[r+1])
                push!(open, (X, x, r + 1))
            end
            continue
        end
        fail(message) = throw(TextError(e.line, message))
        function object(s)
            s = String(strip(s))
            isempty(s) && fail("a value is missing")
            if startswith(s, r"&\d+$")
                return get(() -> fail("there is no object `$s`"), objects, parse(Int, s[2:end]))
            end
            local x = tryparse(Int, s; base=10)
            x === nothing || return x
            x = Meta.parse(s; raise=false)
            x isa Expr && x.head in (:error, :incomplete) && fail("`$s` is not Julia code")
            try
                return Core.eval(mod, x)
            catch err
                fail("`$s` throws: $(sprint(showerror, err))")
            end
        end
        function object(s, is, what::String)
            local x = object(s)
            return is(x) ? x : fail("`$s` is not $what")
        end
        function binding(s)
            startswith(s, "@") || fail("`$s` is not a global")
            startswith(s, "@&") && return object(s[2:end], x -> x isa UnifiedIR.AnyBinding, "a global")
            local x = Meta.parse(s[2:end]; raise=false)
            x isa Symbol && return GlobalRef(mod, x)
            x isa Expr && x.head === :. && x.args[2] isa QuoteNode || fail("`$s` is not a global")
            return GlobalRef(object(string(x.args[1]), m -> m isa Module, "a module"), x.args[2].value)
        end
        row(names, s) = get(() -> fail("nothing has the name `$s`"), names, s)
        operand(s) =
            s == "undef" ? UNDEF :
            startswith(s, "%") ? rowval(row(values, s[2:end])) :
            startswith(s, r"\$\d+$") ? sparamval(parse(Int, s[2:end])) :
            startswith(s, "@") ? globalval!(b, binding(s)) : literalval!(b, object(s))
        operandlist(s, f=operand) = isempty(s) ? Operand[] : begin
            head, list = splitoperands(s, e.line)
            isempty(head) && list !== nothing || fail("expected `(...)` in place of `$s`")
            map(f, list)
        end
        function pair(s) # of a `stash`
            m = match(r"^(\d+):(?!:)\s*(.+)$"s, s)
            m === nothing && fail("expected `column: value` in place of `$s`")
            return Operand[columnval(parse(Int, m[1])), operand(String(m[2]))]
        end
        function headoperands(s) # what is called or made is the first operand
            head, list = splitoperands(s, e.line)
            list === nothing && fail("expected `(...)`")
            return Operand[operand(head); map(operand, list)]
        end
        function atspace(s)
            r = findoutside(" ", s, e.line)
            return r === nothing ? (s, "") : (s[1:first(r)-1], String(strip(s[last(r)+1:end])))
        end

        k, s = e.kind, e.rest
        inf = kindinfo(k)
        a = 0
        if k === K_THROW_UNDEF_IF_NOT
            x, name = atspace(s)
            xs, a = [operand(x)], literal!(b, object(name))
        elseif k === K_BOUNDSCHECK
            a = findfirst(==(s), ["off", "on", "inherited"])
            a === nothing && fail("expected `off`, `on` or `inherited`")
            xs, a = Operand[], a - 1
        elseif auxkind(k) === AUX_ROW || auxkind(k) === AUX_REGION
            m = match(r"^(?:\^(\w+)(?:\.(\d+))?)?\s*(.*)$"s, s)
            if m[1] !== nothing
                X = row(operations, m[1])
            else
                i = findlast(o -> k === K_EXIT || o[2].kind === (k === K_STASH ? K_TRY : K_ANYLOOP), open)
                i === nothing && fail("there is no operation around it")
                X = open[i][1]
            end
            m[2] === nothing || k === K_CONTINUE || fail("only `continue` names a region")
            region = parse(Int, something(m[2], "1"))
            k === K_CONTINUE && !(region in eachindex(get(regionsof, X, 1:0))) && fail("there is no such region")
            a = k === K_CONTINUE ? regionsof[X][region] : X
            xs = k === K_STASH ? reduce(vcat, operandlist(String(m[3]), pair); init=Operand[]) : operandlist(String(m[3]))
        elseif auxkind(k) === AUX_NUMBER
            a = something(tryparse(Int, s), 0)
            a > 0 || fail("expected a number")
            xs = Operand[]
        elseif k === K_INVOKE || k === K_INVOKE_MODIFY
            x, call = atspace(s)
            a, xs = literal!(b, object(x)), headoperands(call)
        elseif auxkind(k) === AUX_LITERAL && inf.maxoperands > 1
            x, list = splitoperands(s, e.line)
            list === nothing && fail("expected `(...)`")
            a, xs = literal!(b, object(x)), map(operand, list)
        elseif auxkind(k) === AUX_LITERAL
            x, y = inf.maxoperands == 1 ? atspace(s) : (s, "")
            a = literal!(b, inf.auxtype === UnifiedIR.AnyBinding ? binding(x) : object(x))
            xs = inf.maxoperands == 1 ? [operand(y)] : Operand[]
        elseif k === K_CALL || k === K_NEW || k === K_SPLATNEW
            xs = headoperands(s)
        elseif inf.minoperands == inf.maxoperands == 1
            isempty(s) && fail("`$(inf.name)` needs an operand")
            xs = [operand(s)]
        else
            xs = operandlist(s)
        end

        if isoperation(k)
            i, rs = operation!(b, k, length(e.unordered), a)
            regionsof[i] = rs
        else
            i = row!(b, k, a)
        end
        foreach(x -> operand!(b, x), xs)
        isempty(e.type) || settype!(ir, i, object(e.type, istype, "a type"))
        names = String[]
        for part in splitlist(e.attributes, e.line)
            '=' in part || fail("expected `name=value` in place of `$part`")
            name, x = split(part, '='; limit=2)
            name in names && fail("`$name` twice")
            push!(names, name)
            if name == "flag"
                setflag!(ir, i, UInt32(object(x, v -> v isa Integer && 0 <= v <= typemax(UInt32), "a flag")))
            elseif name == "info"
                setinfo!(ir, i, object(x))
            elseif name == "loc"
                t = ir.body.stmts[i]
                loc = object(x, v -> v isa NTuple{3,Integer} && all(n -> n == n % Int32, v), "a location")
                ir.body.stmts[i] = Stmt(t.kind, t.region, t.offset, t.noperands, t.aux, map(Int32, loc))
            else
                c = column(ir, Symbol(name))
                c === nothing && fail("there is no column `$name`")
                c.values[i] = startswith(x, r"%\w+$") ? operand(String(x)) :
                    object(c.remap === nothing ? x : replace(x, r"%\w+" => v -> "rowval($(row(values, v[2:end])))"))
            end
        end
        if isoperation(k)
            open!(b, first(rs); unordered=e.unordered[1])
            push!(open, (i, e, 1))
        end
    end
    finish!(b)
    problems = check ? verify(ir) : Problem[]
    isempty(problems) || throw(TextError(0, string("not a valid body: ", join(problems, "; "))))
    return ir
end

"Can the type column hold this? A `Type` or an element of the compiler's lattice."
istype(@nospecialize(T)) = T isa Type || applicable(Compiler.widenconst, T) && !(T isa Union{TypeVar,Core.TypeofVararg})

sameobject(@nospecialize(x), @nospecialize(y)) = x === y || typeof(x) === typeof(y) && isequal(x, y)

"""
    difference(a, b; code=false)

What the first difference between two bodies is, or `nothing`: in the rows and their regions, all
that is known of a row, and the marks. The numbers of literals do not count, only the objects.
If `code`, neither do types, call info, locations and extra columns.
"""
function difference(a::IR, b::IR; code::Bool=false)
    x, y = a.body, b.body
    nrows(x) == nrows(y) || return "$(nrows(x)) and $(nrows(y)) rows"
    x.regions == y.regions || return "other regions"
    map(c -> c.name, a.columns) == map(c -> c.name, b.columns) || return "other extra columns"
    for i in 1:nrows(x)
        differ(what, v, w) = "row $i has $what $(repr(v)) and $(repr(w))"
        kind(x, i) === kind(y, i) || return differ("the kind", kind(x, i), kind(y, i))
        noperands(x, i) == noperands(y, i) || return differ("operands", operands(x, i), operands(y, i))
        for (v, w) in zip(operands(x, i), operands(y, i))
            same = isliteral(v) && isliteral(w) || isglobal(v) && isglobal(w) ? sameobject(literal(x, v), literal(y, w)) : v === w
            same || return differ("the operand", v, w)
        end
        f = auxkind(kind(x, i)) === AUX_LITERAL ? auxvalue : aux
        sameobject(f(x, i), f(y, i)) || return differ("the `aux`", f(x, i), f(y, i))
        rowflag(a, i) === rowflag(b, i) || return differ("the flags", rowflag(a, i), rowflag(b, i))
        code && continue
        sameobject(rowtype(a, i), rowtype(b, i)) || return differ("the type", rowtype(a, i), rowtype(b, i))
        sameobject(rowinfo(a, i), rowinfo(b, i)) || return differ("the info", rowinfo(a, i), rowinfo(b, i))
        sameobject(location(x, i), location(y, i)) || return differ("the location", location(x, i), location(y, i))
        for (c, d) in zip(a.columns, b.columns)
            sameobject(c.values[i], d.values[i]) || return differ("`$(c.name)`", c.values[i], d.values[i])
        end
    end
    return nothing
end
