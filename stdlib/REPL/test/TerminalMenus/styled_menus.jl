# This file is a part of Julia. License is MIT: https://julialang.org/license

# Styled strings are printed with escape codes if the output has colors, and as plain text otherwise

@testset "styled menus" begin
    function printed(menu, cursor; color)
        buf = IOBuffer()
        TerminalMenus.printmenu(IOContext(buf, :color => color), menu, cursor; init=true)
        return String(take!(buf))
    end
    red(str) = "\e[31m$str\e[39m"
    green(str) = "\e[32m$str\e[39m"

    options = [styled"{red:one}", styled"two", styled"{green:th\nree}"]
    cursor, up_arrow, down_arrow = styled"{red:>^v}"
    checked, unchecked = styled"[{green:X}]", styled"[{red:-}]"

    menu = RadioMenu(options; pagesize=2, cursor, up_arrow, down_arrow)
    @test printed(menu, 1; color=false) == "\e[2K > one\r\n\e[2Kv  two"
    @test printed(menu, 1; color=true) == "\e[2K $(red('>')) $(red("one"))\r\n\e[2K$(red('v'))  two"
    @test printed(menu, 3; color=false) == "\e[2K^  two\r\n\e[2K > th\\nree"
    str = printed(menu, 3; color=true)
    @test startswith(str, "\e[2K$(red('^'))  two\r\n\e[2K $(red('>')) \e[32mth")
    @test replace(str, r"\e\[\d+m" => "") == printed(menu, 3; color=false)

    menu = MultiSelectMenu(options; pagesize=2, selected=[1], cursor, down_arrow, checked, unchecked)
    header = "\e[2K$(TerminalMenus.header(menu))\r\n"
    @test printed(menu, 1; color=false) == header * "\e[2K > [X] one\r\n\e[2Kv  [-] two"
    @test printed(menu, 1; color=true) == header *
        "\e[2K $(red('>')) [$(green('X'))] $(red("one"))\r\n\e[2K$(red('v'))  [$(red('-'))] two"

    menu = Pager(styled"{red:one\r\ntwo}\nthree\n")
    header = "\e[2K(3 / 3) 100%\r\n"
    @test printed(menu, 1; color=false) == header * "\e[2K > one\r\n\e[2K   two\r\n\e[2K   three"
    @test printed(menu, 1; color=true) == header *
        "\e[2K > $(red("one"))\r\n\e[2K   $(red("two"))\r\n\e[2K   three"

    # the legacy interface
    TerminalMenus.config(charset=:ascii)
    menu = RadioMenu(options; pagesize=2, warn=false)
    @test printed(menu, 1; color=false) == "\e[2K > one\r\n\e[2Kv  two"
    @test printed(menu, 1; color=true) == "\e[2K > $(red("one"))\r\n\e[2Kv  two"
    try
        TerminalMenus.config(; cursor, checked)
        menu = MultiSelectMenu(options; pagesize=1, selected=[1], warn=false)
        header = "\e[2K$(TerminalMenus.header(menu))\r\n"
        @test printed(menu, 1; color=false) == header * "\e[2Kv> [X] one"
        @test printed(menu, 1; color=true) == header * "\e[2Kv$(red('>')) [$(green('X'))] $(red("one"))"
    finally
        TerminalMenus.config(charset=:ascii)
    end
end
