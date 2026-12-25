# This file is a part of Julia. License is MIT: https://julialang.org/license

# The printer. This file does not participate in bootstrapping: like `ssair/show.jl`, it is
# included when the rest of Base is there.
#
#     func(%1::Any, %2::Int64) {
#       loop ^3 (%2) {
#         param %4::Int64
#         %5 = call @Base.slt_int(%4, 10)::Bool
#         if ^6 %5 {
#           continue ^3 (%4)
#         } else {
#           exit ^3 (%4)
#         }
#         unreachable
#       }
#       out %10::Int64
#       return %10
#     }
#
# `%i` is the value of row i and `^i` the operation in row i; `^i.k` is its k-th region. `@M.x`
# is a constant global, `$i` a static parameter, anything else a literal. Every row has its own
# line, except for `param`s and `out`s without attributes, so the numbers can be counted. In a
# `stash`, `k: x` says that column `k` of the state of the `try` becomes `x`. What
# else is known of a row stands behind it: `::type`, unless that is `Any` for a row without a
# value; then, in brackets, `flag`, if it is not 0, and the extra columns that do not have their
# default value.
#
# A literal is printed such that its text gives the same object again where that is easy: a number
# has its type, if one does not see it. But text cannot hold every object. In an `IOContext` where
# `:unifiedir_objects` is a `Vector{Any}`, each object, but for a few whose text is as good, is put
# there and printed as `&n`, its number; and the call info and the location of rows are printed
# too. `exact_text` does this.
# With text and objects, everything that belongs to the rows can be read back.

using Base: show, print, println, IO, IOContext, sprint, get, repr, string

function print_object(io::IO, @nospecialize(x))
    objects = get(io, :unifiedir_objects, nothing)
    if objects isa Vector{Any}
        if x isa Union{Bool,Int,Nothing} || x isa Type && (x === Any || x === Union{})
            print(io, x)
        else
            push!(objects, x)
            print(io, "&", length(objects))
        end
    elseif x isa Function && isdefined(typeof(x), :instance)
        print(io, nameof(x))
    elseif x isa Union{Int8,Int16,Int32,Int64,Int128} && !(x isa Int)
        print(io, typeof(x), "(", x, ")") # which `show` leaves out
    elseif x isa GlobalRef
        print(io, "GlobalRef(", x.mod, ", ", repr(x.name), ")")
    elseif x isa QuoteNode
        print(io, "QuoteNode(")
        print_object(io, x.value)
        print(io, ")")
    else
        text = repr(x; context=IOContext(io, :limit => true, :module => Main))
        text = Base.replace(text, '\n' => ' ')
        print(io, length(text) > 100 ? string(Base.first(text, 97), "...") : text)
    end
    return nothing
end

function print_binding(io::IO, @nospecialize(x))
    print(io, "@")
    if x isa GlobalRef && get(io, :unifiedir_objects, nothing) === nothing
        print(io, x)
    else
        print_object(io, x)
    end
end

function print_operand(io::IO, b::Body, x::Operand)
    if isrow(x)
        print(io, "%", rowof(x))
    elseif isliteral(x) || isglobal(x)
        k = index30(x)
        if !(1 <= k <= length(b.literals))
            print(io, "<literal ", k, ">")
        elseif isliteral(x)
            print_object(io, b.literals[k])
        else
            print_binding(io, b.literals[k])
        end
    elseif issparam(x)
        print(io, "\$", sparamof(x))
    elseif x === UNDEF
        print(io, "undef")
    elseif iscolumn(x)
        print(io, columnof(x), ":")
    else
        print(io, "<", x === NOVALUE ? "no value" : isstandin(x) ? "stand-in" : "invalid", ">")
    end
    return nothing
end

Base.show(io::IO, x::Operand) =
    isliteral(x) || isglobal(x) ? print(io, isliteral(x) ? "literal(" : "global(", index30(x), ")") :
    print_operand(io, Body(), x)
Base.show(io::IO, k::Kind) =
    1 <= k.id <= length(KINDS) ? print(io, "K_", k === K_EXTOP ? "EXTOP" : k === K_ANYLOOP ? "ANYLOOP" : Base.uppercase(string(kindinfo(k).name))) :
    print(io, "Kind(", k.id, ")")

function print_operands(io::IO, b::Body, xs::Operands, from::Int=1)
    print(io, "(")
    for k in from:length(xs)
        k == from || print(io, iscolumn(xs[k-1]) ? " " : ", ")
        print_operand(io, b, xs[k])
    end
    print(io, ")")
end

# The row without its name, type and attributes.
function print_stmt(io::IO, b::Body, i::Int)
    k = kind(b, i)
    xs = operands(b, i)
    print(io, kindinfo(k).name)
    if isoperation(k)
        print(io, " ^", i)
    end
    a = auxkind(k)
    if k === K_THROW_UNDEF_IF_NOT
        print(io, " ")
        print_operand(io, b, xs[1])
        print(io, " ")
        print_object(io, auxvalue(b, i))
        return
    elseif k === K_BOUNDSCHECK
        print(io, " ", aux(b, i) == BOUNDSCHECK_OFF ? "off" : aux(b, i) == BOUNDSCHECK_ON ? "on" : "inherited")
    elseif a === AUX_LITERAL && kindinfo(k).auxtype === AnyBinding
        print(io, " ")
        print_binding(io, auxvalue(b, i))
    elseif a === AUX_LITERAL
        print(io, " ")
        print_object(io, auxvalue(b, i))
    elseif a === AUX_ROW
        print(io, " ^", target(b, i))
    elseif a === AUX_REGION
        r = targetregion(b, i)
        n = regionnumber(b, r)
        print(io, " ^", target(b, i))
        n == 1 || print(io, ".", n)
    elseif a === AUX_NUMBER
        print(io, " ", aux(b, i))
    end
    if k === K_CALL || k === K_INVOKE || k === K_INVOKE_MODIFY || k === K_NEW || k === K_SPLATNEW
        # the first operand is what is called or made
        print(io, " ")
        print_operand(io, b, xs[1])
        print_operands(io, b, xs, 2)
    elseif a === AUX_LITERAL && kindinfo(k).maxoperands > 1
        # also if there are none, so that one sees where the literal ends
        k === K_EXT || print(io, " ")
        print_operands(io, b, xs)
    elseif kindinfo(k).minoperands == kindinfo(k).maxoperands == 1
        print(io, " ")
        print_operand(io, b, xs[1])
    elseif !isempty(xs)
        print(io, " ")
        print_operands(io, b, xs)
    end
    return nothing
end

print_type(io::IO, @nospecialize(T)) = (print(io, "::"); print_object(io, T))

function hasattributes(io::IO, ir::IR, i::Int)
    ir.flag[i] == 0 || return true
    if get(io, :unifiedir_objects, nothing) !== nothing
        (rowinfo(ir, i) === nothing && location(ir.body, i) === NOLOC) || return true
    end
    for c in ir.columns
        c.values[i] === c.default || return true
    end
    return false
end

function print_attributes(io::IO, ir::IR, i::Int)
    hasattributes(io, ir, i) || return
    parts = String[]
    ir.flag[i] == 0 || push!(parts, string("flag=0x", string(ir.flag[i], base=16)))
    if get(io, :unifiedir_objects, nothing) !== nothing
        info = rowinfo(ir, i)
        info === nothing || push!(parts, string("info=", sprint(print_object, info; context=io)))
        loc = location(ir.body, i)
        loc === NOLOC || push!(parts, string("loc=", (Int(loc[1]), Int(loc[2]), Int(loc[3]))))
    end
    for c in ir.columns
        c.values[i] === c.default && continue
        push!(parts, string(c.name, "=", sprint(print_object, c.values[i]; context=io)))
    end
    print(io, "  [")
    Base.join(io, parts, ", ")
    print(io, "]")
end

function print_binder(io::IO, ir::IR, i::Int)
    print(io, "%", i)
    print_type(io, ir.type[i])
end

# Print the `param` or `out` rows from `i` on, as many as fit on one line; returns the last one.
function print_binders(io::IO, ir::IR, i::Int)
    k = kind(ir.body, i)
    print(io, kindinfo(k).name, " ")
    print_binder(io, ir, i)
    if hasattributes(io, ir, i)
        print_attributes(io, ir, i)
        return i
    end
    while i < nrows(ir.body) && kind(ir.body, i + 1) === k && !hasattributes(io, ir, i + 1)
        i += 1
        print(io, ", ")
        print_binder(io, ir, i)
    end
    return i
end

function print_row(io::IO, ir::IR, i::Int)
    k = kind(ir.body, i)
    hasvalue(k) && print(io, "%", i, " = ")
    print_stmt(io, ir.body, i)
    if hasvalue(k) || ir.type[i] !== Any
        print_type(io, ir.type[i])
    end
    print_attributes(io, ir, i)
end

function print_ir(io::IO, ir::IR)
    b = ir.body
    ends = Int[]  # the regions that are open, but for the body
    pad() = print(io, "  "^min(length(ends) + 1, 40)) # so that the size of the text stays linear
    print_open(r::Int) = println(io, isunordered(b, r) ? " unordered {" : " {")
    isempty(b.regions) && return println(io, "func: no rows")
    print(io, "func")
    args = params(b, 1)
    i = 0
    if !isempty(args) && !Base.any(i::Int -> hasattributes(io, ir, i), args)
        print(io, "(")
        for a in args
            a == 1 || print(io, ", ")
            print_binder(io, ir, a)
        end
        print(io, ")")
        i = last(args)
    end
    print_open(1)
    while i < nrows(b)
        i += 1
        k = kind(b, i)
        pad()
        if isbinder(k)
            i = print_binders(io, ir, i)
        else
            print_row(io, ir, i)
        end
        if isoperation(k)
            r = first(regions(b, i))
            print_open(r)
            push!(ends, r)
            continue
        end
        println(io)
        while !isempty(ends) && terminator(b, ends[end]) == i
            r = pop!(ends)
            X = owner(b, r)
            pad()
            print(io, "}")
            if r < nregions(b) && owner(b, r + 1) == X
                o = kind(b, X)
                print(io, o === K_IF ? " else" : o === K_TRY ? " catch" : " also")
                print_open(r + 1)
                push!(ends, r + 1)
                break
            end
            println(io)
        end
    end
    println(io, "}")
end

"""
    exact_text(ir) -> text, objects

The printed form of `ir` that can be read back, given the objects that the text names by number.
"""
function exact_text(ir::IR)
    objects = Any[]
    text = sprint(print_ir, ir; context=:unifiedir_objects => objects)
    return text, objects
end

Base.show(io::IO, ::MIME"text/plain", ir::IR) = print_ir(io, ir)
Base.show(io::IO, ir::IR) = print(io, "IR with ", nrows(ir.body), " rows and ", length(ir.body.regions), " regions")
Base.show(io::IO, b::Body) = print(io, "Body with ", nrows(b), " rows and ", nregions(b), " regions")

Base.show(io::IO, p::Problem) = print(io, p.row == 0 ? "body" : string("row ", p.row), ": ", p.message, " (", p.number, ")")

"Print the body and what `verify` says of it, if it is not valid, and throw."
function check(ir::IR, io::IO=Core.stderr)
    problems = verify(ir)
    isempty(problems) && return ir
    Base.foreach(p::Problem -> println(io, p), problems)
    try
        print_ir(io, ir) # the tables may be damaged
    catch
        println(io, "... and it cannot be printed")
    end
    throw(ArgumentError(string("invalid IR: ", problems[1])))
end
