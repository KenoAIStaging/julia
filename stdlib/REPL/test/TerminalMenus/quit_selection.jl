# This file is a part of Julia. License is MIT: https://julialang.org/license

@testset "Quit Selection" begin
    menu = RadioMenu(["a", "b", "c"]; warn=false)
    @test simulate_input(menu, 'q') == -1

    menu = MultiSelectMenu(["a", "b", "c"]; warn=false)
    @test simulate_input(menu, 'q') == Set{Int}()

    menu = RadioMenu(["a", "b", "c"]; charset=:ascii)
    @test simulate_input(menu, 'q') == -1

    menu = MultiSelectMenu(["a", "b", "c"]; charset=:ascii)
    @test simulate_input(menu, 'q') == Set{Int}()

    menu = RadioMenu(["a", "b", "c"]; on_cancel=nothing)
    @test simulate_input(menu, 'q') |> isnothing

    menu = MultiSelectMenu(["a", "b", "c"]; on_cancel=nothing)
    @test simulate_input(menu, 'q') |> isnothing

    # other values, which replace what was selected before
    menu = RadioMenu(["a", "b", "c"]; on_cancel=0, charset=:ascii)
    @test simulate_input(menu, :down, 'q') == 0
    menu = MultiSelectMenu(["a", "b", "c"]; on_cancel=Set([-1]), charset=:ascii)
    @test simulate_input(menu, :enter, :down, :enter, 'q') == Set([-1])

    # a value for `on_cancel` is enough to get the new interface
    @test RadioMenu(["a", "b", "c"]; on_cancel=0) isa TerminalMenus.ConfiguredMenu
    @test MultiSelectMenu(["a", "b", "c"]; on_cancel=Set([-1])) isa TerminalMenus.ConfiguredMenu

    # ctrl-c
    menu = RadioMenu(["a", "b", "c"]; on_cancel=nothing)
    @test_throws InterruptException simulate_input(menu, '\x03')
    menu = RadioMenu(["a", "b", "c"]; on_cancel=nothing, ctrl_c_interrupt=false)
    @test simulate_input(menu, '\x03') === nothing
    menu = MultiSelectMenu(["a", "b", "c"]; on_cancel=nothing, ctrl_c_interrupt=false)
    @test simulate_input(menu, :enter, '\x03') === nothing
end

@testset "Use a menu again after it was cancelled" begin
    menu = RadioMenu(["a", "b", "c"]; on_cancel=nothing)
    @test simulate_input(menu, 'q') === nothing
    @test simulate_input(menu, :down, :enter) == 2
    @test simulate_input(menu, 'q') === nothing

    for kws in ((charset=:ascii,), (warn=false,))
        menu = MultiSelectMenu(["a", "b", "c"]; kws...)
        @test simulate_input(menu, 'q') == Set{Int}()
        @test simulate_input(menu, :enter, 'd') == Set([1])
        @test simulate_input(menu, 'q') == Set{Int}()
    end

    menu = MultiSelectMenu(["a", "b", "c"]; on_cancel=nothing)
    @test simulate_input(menu, :enter, 'q') === nothing
    # done with nothing selected
    @test simulate_input(menu, 'd') == Set{Int}()
    @test simulate_input(menu, 'q') === nothing
    @test simulate_input(menu, :down, :enter, 'd') == Set([2])
    @test simulate_input(menu, 'q') === nothing
    TerminalMenus.printmenu(IOBuffer(), menu, 1; init=true)
    @test menu.selected === nothing
    @test simulate_input(menu, 'a', 'd') == Set([1, 2, 3])
    @test menu.on_cancel === nothing
end
