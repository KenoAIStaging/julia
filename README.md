# Tools for `next`

`next` is an integration branch in the style of linux-next: master of JuliaLang/julia plus all bug-fix branches of this fork that their lists call ready. It is **made again from nothing** each time, so it is force-pushed: don't base work on it, and don't merge it. Each rebuild is also kept as `next-YYYYMMDD`.

- `bin/next` rebuilds it. `Trees.tsv` has the branches in merge order with the commit that went in, `Excluded.tsv` what was left out and why, `merge.log` how each merge went, and `Conflicts.tsv` what is left out because of a conflict that nobody has solved yet.
- Which branches: the tables "PR open" and "Ready, no PR yet" of the overview issues #5, #7, #8 and #42. A row whose note says "please wait", "don't merge yet" and the like is left out, so the lists control it. By hand: `exclude.tsv`, `include.tsv`, `order.tsv` (what goes before what), `groups.tsv` (one combined branch in place of several), `late.tsv` (goes last because it conflicts).
- Conflicts: `rr-cache` has the resolutions that git remembers (rerere), and `fixups/BRANCH.patch` is applied to the merge of that branch, for merges that are clean but wrong. In tests and NEWS.md, additions of both sides are kept without asking. For a new conflict: `bin/resolve BRANCH`, solve it, commit, `bin/next --offline`.
- A branch that breaks the build or the tests of the others goes into `exclude.tsv` with the reason until it is repaired.
- Not in it: fixes for other repositories (LLVM, Distributed.jl, ...) and fixes only for release branches.

## Setup

    mkdir next && cd next
    git clone -b next-tools https://github.com/KenoAIStaging/julia.git tools
    git init julia
    git -C julia remote add upstream https://github.com/JuliaLang/julia.git
    git -C julia remote add staging https://github.com/KenoAIStaging/julia.git
    git -C julia config rerere.autoupdate true
    NEXT_JULIA=/path/to/a/recent/julia tools/bin/next        # the result is the branch `next` in julia/

It needs git, Python 3, `gh` (reads the overview issues) and a Julia that knows the newest syntax (checks that merged test files parse). A rebuild takes about four minutes.
Store resolutions only with `bin/rr import DIR`, which takes complete pairs: git applies the difference between the two files of a pair, so a mixed pair gives wrong content without an error.
After a rebuild: build Julia, run the tests, then push `next` with `--force-with-lease`, and a copy as `next-YYYYMMDD`.
