# ask.jl DIR FILE FROM OUT LIMIT: one line per query of DIR/FILE: number, answer (0, 1, 7 stack overflow, 8 other error), µs. LIMIT s end the process (SIGALRM)
include("pre.jl"); const DIR, FILE, FROM, OUT, LIMIT = ARGS[1], ARGS[2], parse(Int, ARGS[3]), ARGS[4], parse(Int, ARGS[5]); prelude(FILE)
function go()
    io = open(OUT, "a"); sub(Tuple{Int}, Tuple{Any})
    for (i, l) in enumerate(eachline("$DIR/$FILE"))
        i < FROM && continue
        k, a, b = split(l, '\t'); X = try Codec.dec(a) catch; continue end; Y = k == "f" ? nothing : try Codec.dec(b) catch; continue end
        print(io, i, "\t"); flush(io); alarm(LIMIT)
        if k == "f"   # a type in a flat union with itself
            t = @elapsed begin U = Union{Main.Tag, X}; r = string(sub(X, U), sub(U, Union{X, Main.Tag, Missing}), sub(U, X)) end
        else
            t = @elapsed r = string(sub(X, Y))
        end
        alarm(0); println(io, r, "\t", round(1e6t; digits = 1))
    end
    println(io, "end"); close(io)
end
Base.invokelatest(go)
