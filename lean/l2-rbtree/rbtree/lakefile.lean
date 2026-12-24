import Lake
open Lake DSL

/-! VP-L2: a verified red-black tree in pure Lean 4 (core only, no Mathlib, no FFI). -/

package rbtree where
  moreLeancArgs := #["-O3"]

lean_lib RB

@[default_target]
lean_exe «rb-bench» where
  root := `Bench
