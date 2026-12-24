import Lake
open Lake DSL

/-! VP-L1: a pure-Lean 4 sha256sum (core only, no Mathlib, no FFI). -/

package sha256lean where
  moreLeancArgs := #["-O3"]

lean_lib Sha256

@[default_target]
lean_exe «sha256sum-lean» where
  root := `Main

lean_exe padcheck where
  root := `PadCheck
