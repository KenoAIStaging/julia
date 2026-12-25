; This file is a part of Julia. License is MIT: https://julialang.org/license

; RUN: split-file %s %t
; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='RemoveNI' -S %t/cpu.ll | FileCheck %t/cpu.ll
; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='RemoveNI' -S %t/gpu.ll | FileCheck %t/gpu.ll
; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='RemoveNI' -S %t/target-first.ll | FileCheck %t/target-first.ll

; COM: check that the specifications for Julia's address spaces are removed, and nothing else

;--- cpu.ll
; COM: from `jl_create_datalayout`
; CHECK: target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"{{$}}
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128-ni:10:12-pe11:64:64-pe13:64:64"

; CHECK-LABEL: @f
define void @f() {
  ret void
}

;--- gpu.ll
; COM: from GPUCompiler.jl for AMDGPU, whose buffer pointers are non-integral
; CHECK: target datalayout = "e-p:64:64-p1:64:64-p5:32:32-p7:160:256:256:32-p8:128:128-p9:192:256:256:32-i64:64-n32:64-S32-A5-G1-ni:7:8:9"{{$}}
target datalayout = "e-p:64:64-p1:64:64-p5:32:32-p7:160:256:256:32-p8:128:128-p9:192:256:256:32-i64:64-n32:64-S32-A5-G1-ni:10:11:12:13-ni:7:8:9"

; CHECK-LABEL: @f
define void @f() {
  ret void
}

;--- target-first.ll
; COM: from `jl_create_datalayout` for a target with non-integral address spaces, such as WebAssembly
; CHECK: target datalayout = "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-n32:64-S128-ni:1:10:20"{{$}}
target datalayout = "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-n32:64-S128-ni:1:10:20-ni:10:12-pe11:32:32-pe13:32:32"

; CHECK-LABEL: @f
define void @f() {
  ret void
}
