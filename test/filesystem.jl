# This file is a part of Julia. License is MIT: https://julialang.org/license

mktempdir() do dir

    # Create test file
    filename = joinpath(dir, "file.txt")
    text = "123456"
    write(filename, text)

    # test filesystem truncate (shorten)
    file = Base.Filesystem.open(filename, Base.Filesystem.JL_O_RDWR)
    Base.Filesystem.truncate(file, 2)
    text = text[1:2]
    @test length(read(file)) == 2
    close(file)

    # test filesystem truncate (lengthen)
    file = Base.Filesystem.open(filename, Base.Filesystem.JL_O_RDWR)
    Base.Filesystem.truncate(file, 20)
    @test length(read(file)) == 20
    close(file)

    # test filesystem futime
    file = Base.Filesystem.open(filename, Base.Filesystem.JL_O_RDWR)
    Base.Filesystem.futime(file, 1.0, 2.0)
    @test Base.Filesystem.stat(file).mtime == 2.0
    close(file)

    # test filesystem readbytes!
    file = Base.Filesystem.open(filename, Base.Filesystem.JL_O_RDWR)
    res = ones(UInt8, 80)
    Base.Filesystem.readbytes!(file, res)
    @test res == UInt8[text..., (i > 20 for i in (length(text) + 1):length(res))...]
    close(file)

end

import Base.Filesystem: S_IRUSR, S_IRGRP, S_IROTH
@testset "types of permission mask constants" begin
    @test S_IRUSR & ~S_IRGRP == S_IRUSR
    @test typeof(S_IRUSR) == typeof(S_IRGRP) == typeof(S_IROTH)
end

@testset "sendfile between `File`s" begin
    mktempdir() do dir
        src, dst = joinpath(dir, "src"), joinpath(dir, "dst")
        write(src, "123456")
        function copy_range(offset, bytes)
            s = Base.Filesystem.open(src, Base.JL_O_RDONLY)
            d = Base.Filesystem.open(dst, Base.JL_O_WRONLY | Base.JL_O_CREAT | Base.JL_O_TRUNC, 0o600)
            try
                Base.Filesystem.sendfile(d, s, Int64(offset), bytes)
            finally
                close(s)
                close(d)
            end
            return read(dst, String)
        end
        @test copy_range(0, 6) == "123456"
        @test copy_range(1, 3) == "234"
        @test copy_range(0, 0) == ""
        # more than libuv accepts at once, and more than there is
        @test copy_range(0, typemax(Int)) == "123456"
        @test copy_range(2, typemax(Int)) == "3456"

        if Sys.isunix()
            # A file size limit stands in for a full disk: the system copies a part of the data
            # and only reports an error for the rest. It is for the whole process, so use another one.
            script = raw"""
                using Base.Filesystem: open, sendfile, JL_O_RDONLY, JL_O_WRONLY, JL_O_CREAT, JL_O_TRUNC
                s = open(ARGS[1], JL_O_RDONLY)
                d = open(ARGS[2], JL_O_WRONLY | JL_O_CREAT | JL_O_TRUNC, 0o600)
                # from /usr/include/sys/resource.h and signal.h
                RLIMIT_FSIZE, SIGXFSZ, SIG_IGN = 1, 25, Ptr{Cvoid}(1)
                ccall(:signal, Ptr{Cvoid}, (Cint, Ptr{Cvoid}), SIGXFSZ, SIG_IGN)
                old = Ref{NTuple{2,Culong}}()
                systemerror("getrlimit", ccall(:getrlimit, Cint, (Cint, Ptr{Cvoid}), RLIMIT_FSIZE, old) != 0)
                new = Ref((Culong(1000), old[][2]))
                systemerror("setrlimit", ccall(:setrlimit, Cint, (Cint, Ptr{Cvoid}), RLIMIT_FSIZE, new) != 0)
                code = try
                    sendfile(d, s, Int64(0), 3000)
                    0
                catch e
                    e.code
                end
                ccall(:setrlimit, Cint, (Cint, Ptr{Cvoid}), RLIMIT_FSIZE, old)
                print(code)
            """
            write(src, rand(UInt8, 3000))
            cmd = `$(Base.julia_cmd()) --startup-file=no -e $script $src $dst`
            # the limit would also apply to the file of the native code cache
            @test read(addenv(cmd, "JULIA_OBJCACHE" => "0"), String) == string(Base.UV_EFBIG)
        end
    end
end

@testset "Base.Filesystem docstrings" begin
    undoc = Docs.undocumented_names(Base.Filesystem)
    @test_broken isempty(undoc)
    @test undoc == [:File, :Filesystem, :cptree, :futime, :sendfile, :unlink]
end

@testset "write return type" begin
    @test Base.return_types(write, (Base.Filesystem.File, UInt8)) == [Int]
end
