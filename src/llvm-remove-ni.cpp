// This file is a part of Julia. License is MIT: https://julialang.org/license

#include "llvm-version.h"
#include "passes.h"
#include "llvm-codegen-shared.h"

#include <llvm/ADT/STLExtras.h>
#include <llvm/ADT/StringExtras.h>
#include <llvm/Pass.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/PassManager.h>
#include <llvm/Support/Debug.h>

#include "julia.h"

#define DEBUG_TYPE "remove_ni"

using namespace llvm;

namespace {

// Whether `spec` is one of the specifications for our address spaces that `jl_create_datalayout`
// (or GPUCompiler.jl) adds. The target can have non-integral address spaces of its own, such as the
// buffer pointers of AMDGPU, which have to stay.
static bool isJuliaSpec(StringRef spec) JL_NOTSAFEPOINT
{
    if (spec.consume_front("ni:")) {
        return all_of(split(spec, ':'), [] (StringRef str) JL_NOTSAFEPOINT {
            unsigned AS;
            return !str.getAsInteger(10, AS) && AS >= AddressSpace::FirstSpecial && AS <= AddressSpace::LastSpecial;
        });
    }
    return spec.starts_with("pe11:") || spec.starts_with("pe13:");
}

static bool removeNI(Module &M) JL_NOTSAFEPOINT
{
    const std::string &dlstr = M.getDataLayoutStr();
    SmallVector<StringRef, 16> specs;
    StringRef(dlstr).split(specs, '-');
    auto nspecs = specs.size();
    erase_if(specs, isJuliaSpec);
    if (specs.size() == nspecs)
        return false;
    M.setDataLayout(join(specs, "-"));
    return true;
}
}

PreservedAnalyses RemoveNIPass::run(Module &M, ModuleAnalysisManager &AM)
{
    if (removeNI(M)) {
        return PreservedAnalyses::allInSet<CFGAnalyses>();
    }
    return PreservedAnalyses::all();
}
