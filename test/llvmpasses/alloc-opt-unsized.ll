; This file is a part of Julia. License is MIT: https://julialang.org/license

; RUN: opt -enable-new-pm=0 --opaque-pointers=0 -load libjulia-codegen%shlibext -AllocOpt -S %s | FileCheck %s --check-prefixes=TYPED
; RUN: opt -enable-new-pm=1 --opaque-pointers=0 --load-pass-plugin=libjulia-codegen%shlibext --passes='function(AllocOpt)' -S %s | FileCheck %s --check-prefixes=TYPED

; RUN: opt -enable-new-pm=0 --opaque-pointers=1 -load libjulia-codegen%shlibext -AllocOpt -S %s | FileCheck %s --check-prefixes=OPAQUE
; RUN: opt -enable-new-pm=1 --opaque-pointers=1 --load-pass-plugin=libjulia-codegen%shlibext --passes='function(AllocOpt)' -S %s | FileCheck %s --check-prefixes=OPAQUE

; RUN: opt -enable-new-pm=0 --opaque-pointers=1 -load libjulia-codegen%shlibext -AllocOpt -strip-dead-prototypes -instcombine -AllocOpt -S %s | FileCheck %s --check-prefixes=TWICE
; RUN: opt -enable-new-pm=1 --opaque-pointers=1 --load-pass-plugin=libjulia-codegen%shlibext --passes='function(AllocOpt),strip-dead-prototypes,function(instcombine,AllocOpt)' -S %s | FileCheck %s --check-prefixes=TWICE

source_filename = "text"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128-ni:10:11:12:13"
target triple = "x86_64-linux-gnu"

declare {}*** @julia.get_pgcstack()

declare {} addrspace(10)* @julia.gc_alloc_obj({}**, i64, {} addrspace(10)*)

declare void @julia.write_barrier({} addrspace(10)*, ...)

define void @diffejulia_objective__1864_inner_1wrap({} addrspace(10)* %arg, i64 %iv.i) {
entry:
  %i5 = call {}*** @julia.get_pgcstack()
  %i13 = bitcast {}*** %i5 to {}**
  %i14 = getelementptr inbounds {}*, {}** %i13, i64 -12
  %i18 = call noalias nonnull dereferenceable(8000) dereferenceable_or_null(8000) {} addrspace(10)* @julia.gc_alloc_obj({}** %i14, i64 8000, {} addrspace(10)* addrspacecast ({}* inttoptr (i64 139756155247504 to {}*) to {} addrspace(10)*))
  %_malloccache.i = bitcast {} addrspace(10)* %i18 to {} addrspace(10)* addrspace(10)*
  %i23 = getelementptr inbounds {} addrspace(10)*, {} addrspace(10)* addrspace(10)* %_malloccache.i, i64 %iv.i
  store {} addrspace(10)* %arg, {} addrspace(10)* addrspace(10)* %i23, align 8
  %i24 = bitcast {} addrspace(10)* addrspace(10)* %_malloccache.i to {} addrspace(10)*
  call void ({} addrspace(10)*, ...) @julia.write_barrier({} addrspace(10)* %i24, {} addrspace(10)* %arg)
  %l = load {} addrspace(10)*, {} addrspace(10)* addrspace(10)* %i23
  ret void
}

; TYPED:   %[[i0:.+]] = alloca {} addrspace(10)*, i64 1000, align 16
; TYPED:   %[[i1:.+]] = bitcast {} addrspace(10)** %[[i0]] to i8*
; TYPED:   %i18 = bitcast i8* %[[i1]] to {}*
; TYPED:   %_malloccache.i = bitcast {}* %i18 to {} addrspace(10)**
; TYPED:   %i23 = getelementptr inbounds {} addrspace(10)*, {} addrspace(10)** %_malloccache.i, i64 %iv.i
; TYPED:   store {} addrspace(10)* %arg, {} addrspace(10)** %i23, align 8
; TYPED:   %i24 = bitcast {} addrspace(10)** %_malloccache.i to {}*
; TYPED:   %l = load {} addrspace(10)*, {} addrspace(10)** %i23, align 8

; OPAQUE:   %[[i0:.+]] = alloca ptr addrspace(10), i64 1000, align 16
; OPAQUE:   %i23 = getelementptr inbounds ptr addrspace(10), ptr %i18, i64 %iv.i
; OPAQUE:   store ptr addrspace(10) %arg, ptr %i23, align 8
; OPAQUE:   %l = load ptr addrspace(10), ptr %i23, align 8

; JuliaLang/julia#53319: when no allocations are left, `julia.gc_alloc_obj` can be deleted between
; two runs of the pass. One of the declarations that instcombine then adds can get its old address,
; and the second run must not take calls to that one for allocations and delete them.
; A declaration can also get the address of a compare that instcombine deleted, so there are two new
; declarations for each compare.

declare token @llvm.julia.gc_preserve_begin(...)

declare void @llvm.julia.gc_preserve_end(token)

define void @minmax(i8 %a, i16 %b, i32 %c, i64 %d) {
  %pgcstack = call {}*** @julia.get_pgcstack()
  %task = bitcast {}*** %pgcstack to {}**
  %v = call noalias nonnull {} addrspace(10)* @julia.gc_alloc_obj({}** %task, i64 16, {} addrspace(10)* null)
  %cmp.a = icmp sgt i8 %a, 1
  %max.a = select i1 %cmp.a, i8 %a, i8 1
  %min.a = select i1 %cmp.a, i8 1, i8 %a
  %cmp.b = icmp sgt i16 %b, 1
  %max.b = select i1 %cmp.b, i16 %b, i16 1
  %min.b = select i1 %cmp.b, i16 1, i16 %b
  %cmp.c = icmp sgt i32 %c, 1
  %max.c = select i1 %cmp.c, i32 %c, i32 1
  %min.c = select i1 %cmp.c, i32 1, i32 %c
  %cmp.d = icmp sgt i64 %d, 1
  %max.d = select i1 %cmp.d, i64 %d, i64 1
  %min.d = select i1 %cmp.d, i64 1, i64 %d
  %tok = call token (...) @llvm.julia.gc_preserve_begin(i8 %max.a, i8 %min.a, i16 %max.b, i16 %min.b, i32 %max.c, i32 %min.c, i64 %max.d, i64 %min.d)
  call void @llvm.julia.gc_preserve_end(token %tok)
  ret void
}

; TWICE-LABEL: @minmax
; TWICE-NOT: @julia.gc_alloc_obj
; TWICE-DAG: call i8 @llvm.smax.i8(i8 %a, i8 1)
; TWICE-DAG: call i8 @llvm.smin.i8(i8 %a, i8 1)
; TWICE-DAG: call i16 @llvm.smax.i16(i16 %b, i16 1)
; TWICE-DAG: call i16 @llvm.smin.i16(i16 %b, i16 1)
; TWICE-DAG: call i32 @llvm.smax.i32(i32 %c, i32 1)
; TWICE-DAG: call i32 @llvm.smin.i32(i32 %c, i32 1)
; TWICE-DAG: call i64 @llvm.smax.i64(i64 %d, i64 1)
; TWICE-DAG: call i64 @llvm.smin.i64(i64 %d, i64 1)
; TWICE: ret void
