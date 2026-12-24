import Lake
open Lake DSL

/-! VP-F3 bar 4: Lean cross-check of the CRC-32 test set (core Lean only, no Mathlib, no FFI). -/

package crcx where
  moreLeancArgs := #["-O3"]

lean_lib CrcX

@[default_target]
lean_exe crccheck where
  root := `Main
