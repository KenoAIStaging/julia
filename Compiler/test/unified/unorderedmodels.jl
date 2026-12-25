# This file is a part of Julia. License is MIT: https://julialang.org/license

# Larger programs with unordered regions, made as a package makes them: with a `Builder`, from the description of a model
# with clocks, sampled and held values, state, guards and operations of its own. They follow what the public documentation of
# Dyad says that a model means. What is right says a function in plain Julia that is written beside each model.

#######################################
# what a package puts on the `Builder` #
#######################################

"A body that is being made. `clock` is that of the next rows, if clocks stand in a column; `values` are those of other columns."
mutable struct Model
    const b::Builder
    clock::Union{Nothing,Clock}
    const marks::Dict{Symbol,Any}
end
function Model(types...; columns=Column[])
    b = Builder(; unordered=true)
    foreach(c -> addcolumn!(b.ir, c), columns)
    m = Model(b, nothing, Dict{Symbol,Any}())
    return m, (emit!(b, K_PARAM; type) for type in types)...
end
"Give the rows from `first` on, which are all of the open region, the clock and the other marks."
function mark!(m::Model, first::Int)
    for c in m.b.ir.columns, i in first:nrows(m.b.ir.body)
        c.values[i] = c.name === :clock ? m.clock : get(m.marks, c.name, c.default)
    end
end
asoperand(m::Model, x::Operand) = x
asoperand(m::Model, @nospecialize x) = literalval!(m.b, x)
function add!(m::Model, k::Kind, xs...; kw...)
    x = emit!(m.b, k, Operand[asoperand(m, x) for x in xs]...; kw...)
    mark!(m, rowof(x))
    return x
end
call!(m::Model, f, xs...; kw...) = add!(m, K_CALL, f, xs...; kw...)
ext!(m::Model, d, xs...; kw...) = add!(m, K_EXT, xs...; aux=literal!(m.b, d), kw...)

"""
    v, next! = state!(m, init)

`v` is the value that `next!(x)` gives it, from the last tick of the clock, and `init` in the first one.
"""
function state!(m::Model, init)
    later = standin!(m.b)
    return ext!(m, delay, later, init), x -> fulfill!(m.b, later, asoperand(m, x))
end
"The rows that `f` makes run in the ticks in which `c` is `is`. (Clocks in a column.)"
function on!(f, m::Model, c::Operand, is::Bool=true)
    outer = m.clock
    m.clock = Clock(outer, c, is)
    try
        return f()
    finally
        m.clock = outer
    end
end
"""
The rows that `f` makes run if `c` is `true`, and those that `g` makes if not. Each gives a tuple with the values that are used
outside, and the result has one for both. `UNDEF`: there is none. (Clocks as guards.)
"""
function guard!(f, m::Model, c::Operand, g; unordered::Bool=true)
    X, arms = operation!(m.b, K_IF, 2)
    operand!(m.b, c)
    mark!(m, X)
    n = 0
    for (r, h) in zip(arms, (f, g))
        open!(m.b, r; unordered)
        xs = h()
        n = length(xs)
        emit!(m.b, K_EXIT, Operand[asoperand(m, x) for x in xs]...; aux=X)
        close!(m.b)
    end
    outs = Operand[emit!(m.b, K_OUT) for _ in 1:n]
    mark!(m, X)
    return outs
end
"The rows that `f` makes are one step, in their order. `f` gives a tuple of values that are used outside."
function step!(f, m::Model)
    X, arms = operation!(m.b, K_BLOCK, 1)
    mark!(m, X)
    open!(m.b, only(arms))
    xs = f()
    emit!(m.b, K_EXIT, Operand[asoperand(m, x) for x in xs]...; aux=X)
    close!(m.b)
    return Operand[emit!(m.b, K_OUT) for _ in xs]
end
function finished(m::Model, x)
    add!(m, K_RETURN, x)
    ir = finish!(m.b)
    UnifiedIR.check(ir)
    return mark!(annotate!(ir))
end

################
# the programs #
################

# Arithmetic without surprises, for all numbers.
plus(x::Int, y::Int) = x + y
minus(x::Int, y::Int) = x - y
smooth(old::Int, new::Int) = fld(3old + new, 4)
limited(x::Int) = clamp(x, -50, 50)
above(x::Int, y::Int) = x > y
fits(x::Int) = -50 <= x <= 50

# 1. A cascade of two controllers. The fast one has a filter that starts in steady state, `initial y@(clk-1) = u@clk`, and reads the
# demand of the slow one through `latest`. The slow one is a PI controller that stops integrating when its output is
# limited; its state is a struct. Each output is written on its own clock. All clocks stand in a column.
struct Integral
    sum::Int
    islimited::Bool
end
function cascade()
    m, fast, slow, current, speed, setpoint = Model(Bool, Bool, Int, Int, Int; columns=[clockcolumn()])
    demand = on!(m, slow) do
        old, next! = state!(m, Integral(0, false))
        error = call!(m, minus, setpoint, speed)
        moved = call!(m, plus, call!(m, getfield, old, :sum), error)
        sum = call!(m, Core.ifelse, call!(m, getfield, old, :islimited), call!(m, getfield, old, :sum), moved)
        raw = call!(m, plus, sum, error)
        next!(add!(m, K_NEW, Integral, sum, call!(m, ===, call!(m, fits, raw), false)))
        x = call!(m, limited, raw)
        call!(m, tick, :demand, x)
        x
    end
    held, hold! = state!(m, 7)
    now = ext!(m, merge, slow, demand, held)
    hold!(now)
    on!(m, fast) do
        old, next! = state!(m, current)
        filtered = call!(m, smooth, old, current)
        next!(filtered)
        command = call!(m, minus, now, filtered)
        sent = call!(m, tick, :pwm, command)
        call!(m, tick, :log, sent, command)
    end
    return finished(m, now)
end
function cascade_expected(ticks)
    sum, islimited, held, filtered = 0, false, 7, nothing
    return map(ticks) do (fast, slow, current, speed, setpoint)
        events = Any[]
        if slow
            error = setpoint - speed
            islimited || (sum += error)
            islimited = !(-50 <= sum + error <= 50)
            held = clamp(sum + error, -50, 50)
            push!(events, (:demand, held))
        end
        if fast
            filtered = fld(3something(filtered, current) + current, 4)
            push!(events, (:pwm, held - filtered), (:log, nothing, held - filtered))
        end
        held, events
    end
end

# 2. A sampled signal with its history: three samples in an array (`clk-1` to `clk-3`), their largest one, and every third
# sample one is sent on, on a clock that is made from the first. A reset can come while the clock is off, so it is kept on the
# base clock until it is seen. The output is there only in some ticks, and a flag says so. The clocks are guards.
function history()
    m, clk, reset, sample, offset = Model(Bool, Bool, Int, Int)
    waiting, wait! = state!(m, false)
    todo = call!(m, Core.ifelse, reset, true, waiting)
    wait!(call!(m, Core.ifelse, clk, false, todo))
    isthere, sent, largest = guard!(m, clk, () -> (false, UNDEF, UNDEF)) do
        last, next! = state!(m, call!(m, tuple, call!(m, tuple, sample, sample, sample), 0))
        window, count = call!(m, getfield, last, 1), call!(m, getfield, last, 2)
        x = [call!(m, getfield, window, k) for k in 1:3]
        old = call!(m, Core.ifelse, todo, call!(m, tuple, sample, sample, sample), window)
        n = call!(m, Core.ifelse, todo, 0, count)
        third = call!(m, ===, n, 2)
        next!(call!(m, tuple, call!(m, tuple, sample, (call!(m, getfield, old, k) for k in 1:2)...),
            call!(m, Core.ifelse, third, 0, call!(m, plus, n, 1))))
        top = sample
        for k in 1:3
            y = call!(m, getfield, old, k)
            top = call!(m, Core.ifelse, call!(m, above, y, top), y, top)
        end
        call!(m, tick, :window, x...)
        value, = guard!(m, third, () -> (UNDEF,)) do
            (call!(m, tuple, call!(m, emit, :convert, call!(m, plus, sample, offset)), top),)
        end
        (third, value, top)
    end
    guard!(m, isthere, () -> ()) do
        call!(m, tick, :send, call!(m, getfield, sent, 1), call!(m, getfield, sent, 2), largest)
        ()
    end
    return finished(m, isthere)
end
function history_expected(ticks)
    window, count, waiting = nothing, 0, false
    return map(ticks) do (clk, reset, sample, offset)
        events = Any[]
        waiting |= reset
        clk || return false, events
        window = something(window, (sample, sample, sample))
        push!(events, (:window, window...))
        waiting && ((window, count) = ((sample, sample, sample), 0))
        waiting = false
        top, third = max(sample, window...), count == 2
        window, count = (sample, window[1], window[2]), third ? 0 : count + 1
        third && push!(events, (:convert, sample + offset), (:send, 2(sample + offset) + 1, top, top))
        third, events
    end
end

# 3. A device behind functions of a driver, in order by tokens: it is opened in the first tick, latched, and its registers are read
# into a buffer in one step. If the sum of them is right, the answer is written, else the device is reset; then it is
# closed. The registers are memory, `m.a` is what is written.
latch(token::Nothing, m::Cell, x::Int) = (event(:latch, x); (@atomic m.z = x); (x, nothing))
register(m::Cell, k::Int) = (event(:register, k); k * m.a + @atomic m.z)
function driver()
    m, isbad, sample, factor, memory = Model(Bool, Int, Int, Cell)
    isfirst, next! = state!(m, true)
    next!(false)
    opened, = guard!(m, isfirst, () -> (nothing,)) do
        (call!(m, tick, :open),)
    end
    latched = call!(m, latch, opened, memory, sample)
    sum, last = step!(m) do
        # the block waits for its token, which its rows do not need
        ext!(m, hold, call!(m, getfield, latched, 2))
        buffer = add!(m, K_NEW, Plain, 0, nothing)
        x = undef
        for k in 1:3
            x = call!(m, register, memory, k)
            call!(m, setfield!, buffer, :a, call!(m, plus, call!(m, getfield, buffer, :a), x))
        end
        add!(m, K_FOREIGNCALL, buffer; aux=literal!(m.b, SAFEPOINT), type=Nothing)
        (call!(m, getfield, buffer, :a), x)
    end
    done, = guard!(m, isbad, function () # not bad
        target = ext!(m, after, memory, last)
        written = call!(m, setfield!, target, :a, call!(m, Core.Intrinsics.mul_int, sum, factor))
        (call!(m, isa, written, Int),)
    end) do
        (call!(m, isa, call!(m, tick, :reset, last), Nothing),)
    end
    call!(m, tick, :close, done)
    return finished(m, sum)
end
function driver_expected(ticks)
    a, isfirst = 4, true
    return map(ticks) do (isbad, sample, factor, _)
        events = Any[]
        isfirst && push!(events, (:open,))
        isfirst = false
        push!(events, (:latch, sample), (:register, 1), (:register, 2), (:register, 3))
        sum = 6a + 3sample
        isbad ? push!(events, (:reset, 3a + sample)) : (a = sum * factor)
        push!(events, (:close, true))
        sum, events
    end
end

# 4. A pump with modes, which are guards on a state. A sensor that fails gives its last value, with a flag. Columns say where a row
# comes from, in which unit its value is, and that a value must not take the place of one in another unit; and there is the
# clock. A table is an operation of the package.
struct Reading
    value::Int
    isgood::Bool
end
sensor(x::Int) = x % 7 == 3 ? throw(Failure(x)) : 2x
table(x::Int) = (0, 4, 9, 16)[mod(x, 4) + 1]
const OFF, FILLING, HOLDING = 0, 1, 2 # modes
sourcecolumn() = Column(:source, ""; derive=identity)
unitcolumn() = Column(:unit, :none; derive=identity, canreplace = (old, new) -> old === new)
function marked(f, m::Model; kw...)
    before = copy(m.marks)
    merge!(m.marks, kw)
    try
        return f()
    finally
        copy!(m.marks, before)
    end
end
function pump()
    m, clk, isenabled, raw, wanted = Model(Bool, Bool, Int, Int; columns=[clockcolumn(), sourcecolumn(), unitcolumn()])
    level = on!(m, clk) do
        reading = marked(m; source="tank.sensor", unit=:cm) do
            last, next! = state!(m, 0)
            X, rs = operation!(m.b, K_TRY, 2)
            operand!(m.b, UNDEF)
            mark!(m, X)
            open!(m.b, rs[1])
            x = call!(m, sensor, raw)
            emit!(m.b, K_EXIT, x, literalval!(m.b, true); aux=X)
            close!(m.b)
            open!(m.b, rs[2])
            emit!(m.b, K_PARAM)
            emit!(m.b, K_EXIT, last, literalval!(m.b, false); aux=X)
            close!(m.b)
            value, isgood = emit!(m.b, K_OUT), emit!(m.b, K_OUT)
            mark!(m, X)
            marked(() -> mark!(m, rowof(isgood)), m; unit=:none)
            next!(value)
            add!(m, K_NEW, Reading, value, isgood)
        end
        mode, next! = state!(m, OFF)
        level = marked(() -> call!(m, getfield, reading, :value), m; unit=:cm)
        isfull = call!(m, above, level, wanted)
        running = call!(m, Core.ifelse, isfull, HOLDING, FILLING)
        next!(call!(m, Core.ifelse, isenabled, running, OFF))
        speed = marked(m; source="pump.speed", unit=:rpm) do
            isoff, isfilling = call!(m, ===, mode, OFF), call!(m, ===, mode, FILLING)
            moving = on!(m, isoff, false) do
                # a `merge` runs only when one of its sides is there, so this one has a clock of its own
                filling = on!(() -> ext!(m, table, call!(m, minus, wanted, level)), m, isfilling)
                holding = on!(() -> ext!(m, table, 1), m, isfilling, false)
                ext!(m, merge, isfilling, filling, holding)
            end
            ext!(m, merge, isoff, 0, moving)
        end
        call!(m, tick, :speed, speed, call!(m, getfield, reading, :isgood))
        speed
    end
    held, hold! = state!(m, -1)
    now = ext!(m, merge, clk, level, held)
    hold!(now)
    return finished(m, now)
end
function pump_expected(ticks)
    last, mode, held = 0, OFF, -1
    return map(ticks) do (clk, isenabled, raw, wanted)
        events = Any[]
        if clk
            isgood = raw % 7 != 3
            isgood && (last = 2raw)
            held = mode == OFF ? 0 : mode == FILLING ? (0, 4, 9, 16)[mod(wanted - last, 4)+1] : 4
            push!(events, (:speed, held, isgood))
            mode = !isenabled ? OFF : last > wanted ? HOLDING : FILLING
        end
        held, events
    end
end

const DEVICE = Cell(4, nothing, 0)
# The name, how to make it and what is right, random arguments for one tick, chains of events that keep their order, and the
# number of rows that are left of some kinds. (SROA stops at `delay`, so state in a struct or tuple stays whole.)
const MODELS = [
    ("a cascade of two controllers", cascade, cascade_expected, rng -> (rand(rng, Bool), rand(rng, Bool), rand(rng, -9:9), rand(rng, -9:9), rand(rng, -9:9)),
        [[:pwm, :log]], [getfield => 3, :new => 1]),
    ("a signal with its history", history, history_expected, rng -> (rand(rng) < 0.8, rand(rng) < 0.1, rand(rng, -9:9), rand(rng, -9:9)),
        [[:convert, :send]], [getfield => 10, tuple => 5]),
    ("a driver", driver, driver_expected, rng -> (rand(rng) < 0.3, rand(rng, -9:9), rand(rng, -3:3), DEVICE),
        [[:open, :latch, :register, :reset, :close]], [getfield => 1, setfield! => 1, :new => 0]),
    ("a pump with modes", pump, pump_expected, rng -> (rand(rng) < 0.8, rand(rng) < 0.8, rand(rng, 0:20), rand(rng, 0:40)),
        Vector{Symbol}[], [getfield => 0, :new => 0])]

"What is wrong with what a model did, given what is right: the value of each tick and its events, whose order is free but for the chains."
function wrong(outcomes, right, chains)
    length(outcomes) == length(right) || return "ends in tick $(length(outcomes)): $(outcomes[end].value)"
    for (t, (o, (value, events))) in enumerate(zip(outcomes, right))
        o.kind === :returned && o.value === value || return "tick $t: $(o.value), not $value"
        issetequal(o.events, events) && length(o.events) == length(events) || return "tick $t: the events $(o.events), not $events"
        for chain in chains
            of(es) = filter(e -> e[1] in chain, es)
            of(o.events) == of(events) || return "tick $t: the order $(of(o.events)), not $(of(events))"
        end
    end
    return nothing
end
"Run the model before and after `pass`: in the interpreter, natively, and by the judge."
function wrongmodel(pass, (_, make, expected, argument, chains, want), rng::Xoshiro, full::Bool; n::Int=12)
    ticks = [argument(rng) for _ in 1:n]
    inputs() = (DEVICE.a = 4; @atomic DEVICE.z = 0; ticks)
    right = expected(ticks)
    ir = make()
    after = pass(copy(ir))
    options = (; clock=clockof, ext=operate, foreign=CALLED)
    for (what, x) in ("before" => ir, "after" => after), seed in rand(rng, 1:1000, 2)
        w = wrong(run(x, inputs; options..., seed).outcomes, right, chains)
        w === nothing || return "$what, $w"
        w = wrong(runcompiled(x, inputs; rng=Xoshiro(seed)), right, chains)
        w === nothing || return "$what, as native code, $w"
    end
    return broken(pass, ir, [inputs]; want=full ? want : ())
end
