# This file is a part of Julia. License is MIT: https://julialang.org/license

# This file tests the legacy Julia 1.0-1.5 extension interface of TerminalMenus

# A menu that prints itself, with a method of `writeLine` for `IOBuffer` only
mutable struct LegacyCustomMenu <: TerminalMenus.AbstractMenu
    options::Vector{String}
    pagesize::Int
    pageoffset::Int
    selected::Int
end

TerminalMenus.options(m::LegacyCustomMenu) = m.options
TerminalMenus.cancel(m::LegacyCustomMenu) = m.selected = -1
TerminalMenus.pick(m::LegacyCustomMenu, cursor::Int) = (m.selected = cursor; true)
function TerminalMenus.writeLine(buf::IOBuffer, m::LegacyCustomMenu, idx::Int, cursor::Bool)
    print(buf, cursor ? "* " : "- ", m.options[idx])
end

let menu = LegacyCustomMenu(["a", "b"], 2, 0, -1)
    for color in (false, true)
        buf = IOBuffer()
        TerminalMenus.printmenu(IOContext(buf, :color => color), menu, 2; init=true)
        @test String(take!(buf)) == "\e[2K - a\r\n\e[2K * b"
    end
    @test simulate_input(menu, :down, :enter) == 2
end
