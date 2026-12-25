@testset "while loops" begin

test_mod = Module()
Base.set_syntax_version(test_mod, JL_OLD_EDITION)

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    i = 0
    while i < 5
        i = i + 1
        push!(a, i)
    end
    a
end
""") == [1,2,3,4,5]

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    i = 0
    while i < 5
        i = i + 1
        if i == 3
            break
        end
        push!(a, i)
    end
    a
end
""") == [1,2]

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    i = 0
    while i < 5
        i = i + 1
        if isodd(i)
            continue
        end
        push!(a, i)
    end
    a
end
""") == [2,4]

end

@testset "for loops" begin

test_mod = Module()
Base.set_syntax_version(test_mod, JL_OLD_EDITION)

# iteration
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:3
        push!(a, i)
    end
    a
end
""") == [1,2,3]

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:0
        push!(a, i)
    end
    a
end
""") == []

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for _ = 1:3
        push!(a, 1)
    end
    a
end
""") == [1, 1, 1]

# break
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:6
        if i == 3
            break
        end
        push!(a, i)
    end
    a
end
""") == [1, 2]
# Break from inner nested loop
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i in 1:2
       for j in 3:4
           push!(a, (i, j))
           j == 6 && break
       end
    end
    a
end
""") == [(1, 3), (1, 4), (2, 3), (2, 4)]

# continue
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:6
        if isodd(i)
            continue
        end
        push!(a, i)
    end
    a
end
""") == [2, 4, 6]

# Loop variable scope
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:3
        push!(a, i)
        i = 100
    end
    a
end
""") == [1,2,3]

@test JuliaLowering.include_string(test_mod, """
let
    i = 100
    for i = 1:3
    end
    i
end
""") == 100

@test JuliaLowering.include_string(test_mod, """
let
    i = 100
    for outer i = 1:2
        nothing
    end
    i
end
""") == 2

# Fancy for loop left hand side - unpacking and scoping
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    i = 100
    j = 200
    for (i,j) in [('a', 'b'), (1,2)]
        push!(a, (i,j))
    end
    (a, i, j)
end
""") == ([('a', 'b'), (1,2)], 100, 200)

end


@testset "multidimensional for loops" begin

test_mod = Module()
Base.set_syntax_version(test_mod, JL_OLD_EDITION)

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:2, j = 3:4
        push!(a, (i,j))
    end
    a
end
""") == [(1,3), (1,4), (2,3), (2,4)]

@testset "break/continue" begin

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:2, j = 3:4
        push!(a, (i,j))
        break
    end
    a
end
""") == [(1,3)]

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:4, j = 3:4
        if isodd(i)
            continue
        end
        push!(a, (i,j))
    end
    a
end
""") == [(2,3), (2,4), (4,3), (4,4)]

@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:2, j = 1:4
        if isodd(j)
            continue
        end
        push!(a, (i,j))
    end
    a
end
""") == [(1,2), (1,4), (2,2), (2,4)]

# Labeled continue skips to next iteration of the named outer loop
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    @label outer for i = 1:3
        for j = 1:3
            if j == 2
                continue outer
            end
            push!(a, (i,j))
        end
    end
    a
end
""") == [(1,1), (2,1), (3,1)]

# An unlabeled break exits an anonymous `@label` block
@test JuliaLowering.include_string(test_mod, """
@label begin
    break
    error("unreached")
end
""") === nothing

# ... but breaking through a named block is still an error
@test_throws LoweringError JuliaLowering.include_string(test_mod, """
@label named begin
    break
end
""")

# `break` in the iterator of a `for` loop exits that loop, but `continue` there
# belongs to a loop around it
@testset "break in for iterator" for run in (jl_eval, fl_eval)
    @test run(test_mod, """
    let a = []
        for x in Any[1:2, nothing, 5:6], y in @something(x, break)
            push!(a, y)
        end
        a
    end
    """) == [1, 2]

    @test run(test_mod, "for i in (true ? break : 1:1); error(); end") === nothing
    @test_throws "`continue`" run(test_mod, "for i in (true ? continue : 1:1); end")
end

# The first iterators of a comprehension or generator are evaluated outside of its
# functions, so `break` and `continue` there belong to the surrounding loop
@testset "break and continue in iterator of $ex" for (ex, results) in [
        "[y for y in X]" => [[1, 2], [3]]
        "Int[y for y in X]" => [[1, 2], [3]]
        "sum(y for y in X)" => [3, 3]
        "[y for y in X if y > 1]" => [[2], [3]]
        "Int[y for y in X if y > 1]" => [[2], [3]]
        "[y + z for z in 1:1, y in X]" => [[2 3], [4;;]]
        "Int[y + z for z in 1:1, y in X]" => [[2 3], [4;;]]
        "[z for y in X for z in 1:y]" => [[1, 1, 2], [1, 2, 3]]
        "[y for y in [z for z in X]]" => [[1, 2], [3]]
    ], run in (jl_eval, fl_eval)
    code(jump) = """
    let a = []
        for x in Any[1:2, nothing, 3:3]
            push!(a, $(replace(ex, "X" => "@something(x, $jump)")))
        end
        a
    end
    """
    @test run(test_mod, code("continue")) == results
    @test run(test_mod, code("break")) == results[1:1]
end

# ... unlike the rest of it
@testset "$jump in $ex" for ex in [
        "[X for y in 1:2]"
        "Int[X for y in 1:2]"
        "[y for y in 1:2 if X]"
        "[z for y in 1:2 for z in X]"
        "[[z for z in X] for y in 1:2]"
        "[0 for a[X] in 1:2]"
        "Int[0 for a[X] in 1:2]"
    ], jump in ("continue", "break")
    @test_throws "`$jump` outside of a `while` or `for` loop" jl_eval(test_mod, """
    let a = [0]
        for x in 1:2
            $(replace(ex, "X" => "@something(nothing, $jump)"))
        end
    end
    """)
end

# Values of labeled breaks are scope-resolved: variables (not just
# literals) work as break values, including from inside nested scopes
@test JuliaLowering.include_string(test_mod, """
@label begin
    let
        local t = 1
        break _ t
    end
    0
end
""") == 1

@test JuliaLowering.include_string(test_mod, """
@label myblock begin
    let v = 21
        break myblock 2v
    end
    0
end
""") == 42

@test JuliaLowering.include_string(test_mod, """
let a = []
    @label outer for i = 1:10
        x = i * 2
        i == 3 && break outer x
        push!(a, i)
    end
end
""") == 6

# `break` in `while` condition
@test jl_eval(test_mod, """
let
    i = 0
    while (i += 1; i > 3 && break; true)
    end
    i
end
""") == 4

@test jl_eval(test_mod, """
let
    a = []
    for j = 1:2
        i = 0
        while (i += 1; i > 2 && break; true)
        end
        push!(a, i)
    end
    a
end
""") == [3, 3]

end


@testset "Loop variable scope" begin

# Test that `i` is copied in the inner loop
@test JuliaLowering.include_string(test_mod, """
let
    a = []
    for i = 1:2, j = 3:4
        push!(a, (i,j))
        i = 100
    end
    a
end
""") == [(1,3), (1,4), (2,3), (2,4)]

@test JuliaLowering.include_string(test_mod, """
let
    i = 100
    j = 200
    for i = 1:2, j = 3:4
        nothing
    end
    (i,j)
end
""") == (100,200)

@test JuliaLowering.include_string(test_mod, """
let
    i = 100
    j = 200
    for outer i = 1:2, j = 3:4
        nothing
    end
    (i,j)
end
""") == (2,200)

@test JuliaLowering.include_string(test_mod, """
let
    i = 100
    j = 200
    for i = 1:2, outer j = 3:4
        nothing
    end
    (i,j)
end
""") == (100,4)

end

end
