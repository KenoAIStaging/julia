; This file is a part of Julia. License is MIT: https://julialang.org/license

; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(LateLowerGCFrame)' -S %s | FileCheck %s
; RUN: opt --load-pass-plugin=libjulia-codegen%{shlibext} -passes='function(LateLowerGCFrame,FinalLowerGC,instcombine),verify' -S %s | FileCheck %s --check-prefix=OPT

; Test that no undefined pointer is stored into the GC frame, neither one that is undefined
; before the pass nor one that later passes find to be undefined

declare ptr @julia.get_pgcstack()
declare ptr addrspace(10) @alloc()
declare {ptr addrspace(10), i64} @alloc_pair()
declare <2 x ptr addrspace(10)> @alloc_vector()
declare void @safepoint() "julia.safepoint"
declare void @use(ptr addrspace(10))
declare void @use_pair({ptr addrspace(10), i64})
declare void @use_vector(<2 x ptr addrspace(10)>)
declare void @use_slot(ptr)

@constant_a = external global ptr
@constant_b = external global ptr

; What InstCombine makes of a select with an undefined condition
define void @phi_poison(i1 %defined) {
; CHECK-LABEL: @phi_poison
; CHECK: %obj = phi ptr addrspace(10) [ %new, %def ], [ null, %top ]
; CHECK: store ptr addrspace(10) %obj, ptr %gc_slot
; OPT-LABEL: @phi_poison
; OPT: [[OBJ:%.*]] = phi ptr addrspace(10) [ %new, %def ], [ null, %top ]
; OPT: store ptr addrspace(10) [[OBJ]], ptr %gc_slot
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  br i1 %defined, label %def, label %join

def:
  %new = call ptr addrspace(10) @alloc()
  br label %join

join:
  %obj = phi ptr addrspace(10) [ %new, %def ], [ poison, %top ]
  call void @safepoint()
  br i1 %defined, label %use, label %exit

use:
  call void @use(ptr addrspace(10) %obj)
  br label %exit

exit:
  ret void
}

; The same before InstCombine
define void @select_poison(i1 %defined) {
; CHECK-LABEL: @select_poison
; CHECK: %which = phi i1 [ true, %def ], [ poison, %top ]
; CHECK: [[COND:%.*]] = freeze i1 %which
; CHECK-NEXT: %obj = select i1 [[COND]], ptr addrspace(10) %a, ptr addrspace(10) %b
; CHECK: store ptr addrspace(10) %obj, ptr %gc_slot
; OPT-LABEL: @select_poison
; OPT: [[OBJ:%.*]] = phi ptr addrspace(10) [ %new, %def ], [ null, %top ]
; OPT: store ptr addrspace(10) [[OBJ]], ptr %gc_slot
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  br i1 %defined, label %def, label %join

def:
  %new = call ptr addrspace(10) @alloc()
  br label %join

join:
  %which = phi i1 [ true, %def ], [ poison, %top ]
  %a = phi ptr addrspace(10) [ %new, %def ], [ null, %top ]
  %b = phi ptr addrspace(10) [ null, %def ], [ null, %top ]
  %obj = select i1 %which, ptr addrspace(10) %a, ptr addrspace(10) %b
  call void @safepoint()
  br i1 %defined, label %use, label %exit

use:
  call void @use(ptr addrspace(10) %obj)
  br label %exit

exit:
  ret void
}

; Aggregates, also if they are undefined in part
define void @phi_pair(i1 %defined, i64 %x) {
; CHECK-LABEL: @phi_pair
; CHECK: %part = insertvalue { ptr addrspace(10), i64 } zeroinitializer, i64 %x, 1
; CHECK: %pair = phi { ptr addrspace(10), i64 } [ %new, %def ], [ %part, %top ], [ { ptr addrspace(10) null, i64 1 }, %again ]
; CHECK: extractvalue { ptr addrspace(10), i64 } %pair, 0
; CHECK-NEXT: store ptr addrspace(10)
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  %part = insertvalue {ptr addrspace(10), i64} poison, i64 %x, 1
  br i1 %defined, label %def, label %join

def:
  %new = call {ptr addrspace(10), i64} @alloc_pair()
  br label %join

join:
  %pair = phi {ptr addrspace(10), i64} [ %new, %def ], [ %part, %top ], [ {ptr addrspace(10) undef, i64 1}, %again ]
  call void @safepoint()
  br i1 %defined, label %use, label %again

again:
  br label %join

use:
  call void @use_pair({ptr addrspace(10), i64} %pair)
  ret void
}

define void @phi_vector(i1 %defined, <2 x ptr addrspace(10)> %x) {
; CHECK-LABEL: @phi_vector
; CHECK: %part = shufflevector <2 x ptr addrspace(10)> %x, <2 x ptr addrspace(10)> splat (ptr addrspace(10) null), <2 x i32> <i32 1, i32 poison>
; CHECK-NEXT: [[PART:%.*]] = shufflevector <2 x ptr addrspace(10)> %part, <2 x ptr addrspace(10)> splat (ptr addrspace(10) null), <2 x i32> <i32 0, i32 3>
; CHECK: %vector = phi <2 x ptr addrspace(10)> [ %new, %def ], [ [[PART]], %top ]
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  %part = shufflevector <2 x ptr addrspace(10)> %x, <2 x ptr addrspace(10)> poison, <2 x i32> <i32 1, i32 poison>
  br i1 %defined, label %def, label %join

def:
  %new = call <2 x ptr addrspace(10)> @alloc_vector()
  br label %join

join:
  %vector = phi <2 x ptr addrspace(10)> [ %new, %def ], [ %part, %top ]
  call void @safepoint()
  br i1 %defined, label %use, label %exit

use:
  call void @use_vector(<2 x ptr addrspace(10)> %vector)
  br label %exit

exit:
  ret void
}

; Operands that are no part of a merge: what is stored to a slot in the GC frame, passed on or returned
define {ptr addrspace(10), i8} @operands() {
; CHECK-LABEL: @operands
; CHECK: store ptr addrspace(10) null, ptr %slot
; CHECK: call void @use(ptr addrspace(10) null)
; CHECK: ret { ptr addrspace(10), i8 } { ptr addrspace(10) null, i8 1 }
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  %slot = alloca ptr addrspace(10)
  %new = call ptr addrspace(10) @alloc()
  store ptr addrspace(10) %new, ptr %slot
  call void @use_slot(ptr %slot)
  store ptr addrspace(10) poison, ptr %slot
  call void @use_slot(ptr %slot)
  call void @use(ptr addrspace(10) undef)
  ret {ptr addrspace(10), i8} {ptr addrspace(10) poison, i8 1}
}

; Pointers that are merged before they are cast to GC pointers. The constants of an image are
; loaded like this, and InstCombine moves the casts behind the select.
define void @cast(i1 %defined, i1 %c) {
; CHECK-LABEL: @cast
; CHECK: %which = phi i1 [ %c, %def ], [ poison, %top ]
; CHECK: %other = phi ptr [ %a, %def ], [ null, %top ]
; CHECK: [[COND:%.*]] = freeze i1 %which
; CHECK-NEXT: %raw = select i1 [[COND]], ptr %other, ptr %b
; CHECK-NEXT: %obj = addrspacecast ptr %raw to ptr addrspace(10)
; CHECK: store ptr addrspace(10) %obj, ptr %gc_slot
; OPT-LABEL: @cast
; OPT-NOT: {{poison| undef}}
; OPT: ret void
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  %a = load ptr, ptr @constant_a
  %b = load ptr, ptr @constant_b
  br i1 %defined, label %def, label %join

def:
  br label %join

join:
  %which = phi i1 [ %c, %def ], [ poison, %top ]
  %other = phi ptr [ %a, %def ], [ poison, %top ]
  %raw = select i1 %which, ptr %other, ptr %b
  %obj = addrspacecast ptr %raw to ptr addrspace(10)
  call void @safepoint()
  br i1 %defined, label %use, label %exit

use:
  call void @use(ptr addrspace(10) %obj)
  br label %exit

exit:
  ret void
}

; Other pointers can stay undefined
define ptr @untracked(i1 %c, ptr %x) {
; CHECK-LABEL: @untracked
; CHECK: %y = phi ptr [ %x, %def ], [ poison, %top ]
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  br i1 %c, label %def, label %join

def:
  br label %join

join:
  %y = phi ptr [ %x, %def ], [ poison, %top ]
  call void @safepoint()
  ret ptr %y
}

; Nothing to do if the condition is always defined
define void @select_defined(i64 noundef %n) {
; CHECK-LABEL: @select_defined
; CHECK-NOT: freeze
; CHECK: %obj = select i1 %c, ptr addrspace(10) %a, ptr addrspace(10) %b
; CHECK: ret void
top:
  %pgcstack = call ptr @julia.get_pgcstack()
  %a = call ptr addrspace(10) @alloc()
  %b = call ptr addrspace(10) @alloc()
  %c = icmp eq i64 %n, 1
  %obj = select i1 %c, ptr addrspace(10) %a, ptr addrspace(10) %b
  call void @safepoint()
  call void @use(ptr addrspace(10) %obj)
  ret void
}
