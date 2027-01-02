# This file is a part of Julia. License is MIT: https://julialang.org/license

# SPDX-License-Identifier: MIT
# Run this script with each new Julia release to update "../julia.spdx.json".
# It reads the versions of the external standard libraries from their unpacked sources, so build Julia first.

using UUIDs
using Dates
using JSON
using TimeZones
using DataStructures
using TOML

rootdir = joinpath(@__DIR__, "..")
spdxDocument= joinpath(rootdir, "julia.spdx.json")
spdxData= JSON.parsefile(spdxDocument; dicttype=OrderedDict{String, Any})

# At the moment we can only update a few items automatically with each release.
# These are the crucial elements to make a new version of the SPDX file.
# Any other changes (ex. adding or removing of external dependencies, updating copyright text, etc.) must be performed manually
spdxData["documentNamespace"]= "https://julialang.org/spdxdocs/julia-spdx-" * string(uuid4())
spdxData["creationInfo"]["created"]=  Dates.format(now(tz"UTC"), "yyyy-mm-ddTHH:MM:SS") * "Z"

# Read the variables that are set in a `*.version` file
function parse_version_file(filepath)
    vars = Dict{String, String}()
    for line in eachline(filepath)
        m = match(r"^(\w+)\s*:?=\s*(\S+)", line)
        isnothing(m) || (vars[m[1]] = m[2])
    end
    return vars
end

function parse_stdlib_version(filepath)
    name = first(splitext(basename(filepath)))
    sha1 = parse_version_file(filepath)[uppercase(name) * "_SHA1"]
    project = joinpath(rootdir, "stdlib", "$name-$sha1", "Project.toml")
    isfile(project) || error("$project not found, build Julia first")
    return get(TOML.parsefile(project), "version", nothing)
end

function parse_dep_version(filepath)
    vars = parse_version_file(filepath)
    name = uppercase(first(splitext(basename(filepath))))
    # LIBUV_VER is only a major version, the full one is in the name of the branch
    if haskey(vars, name * "_VER") && name != "LIBUV"
        return vars[name * "_VER"]
    end
    m = match(r"\d+\.\d+\.\d+(-dev)?$", get(vars, name * "_BRANCH", ""))
    return isnothing(m) ? nothing : m.match
end

# The "sourceInfo" of a package names the file that determines its version
function find_version(pkg)
    # OpenBLAS comes with its own LAPACK, LAPACK_VER is only for builds without OpenBLAS
    pkg["name"] == "LAPACK" && return
    m = match(r"(deps|stdlib)/\w+\.version$", get(pkg, "sourceInfo", ""))
    isnothing(m) && return
    filepath = joinpath(rootdir, m.match)
    isfile(filepath) || return
    return m[1] == "stdlib" ? parse_stdlib_version(filepath) : parse_dep_version(filepath)
end

for pkg in spdxData["packages"]
    if pkg["SPDXID"] == "SPDXRef-JuliaMain"
        pkg["versionInfo"]= readline(joinpath(rootdir, "VERSION"))
        pkg["downloadLocation"]= "git+https://github.com/JuliaLang/julia.git@v" * pkg["versionInfo"]
        continue
    else
        version = find_version(pkg)
        if isnothing(version)
            @warn "No version found for $(pkg["name"])"
            delete!(pkg, "versionInfo") # no version is better than an old one
        else
            pkg["versionInfo"] = version
        end
    end
end

open(spdxDocument, "w") do f
    # JSON.jl 0.21 writes a newline at the end, 1.x doesn't
    println(f, rstrip(JSON.json(spdxData, 4)))
end
