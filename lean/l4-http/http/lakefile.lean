import Lake
open Lake DSL

/-! VP-L4: pure-Lean parser combinators + HTTP/1.1 message parser/printer, core only, no Mathlib, no FFI. -/

package http where
  moreLeancArgs := #["-O3"]

lean_lib Http

@[default_target]
lean_exe httpparse where
  root := `Main
