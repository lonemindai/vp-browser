import Lake
open Lake DSL

/-! VP-L3: a pure-Lean PNG decoder with DEFLATE underneath (core only, no Mathlib, no FFI). -/

package png where
  moreLeancArgs := #["-O3"]

lean_lib Png

@[default_target]
lean_exe pngdec where
  root := `Main

lean_exe pngdemo where
  root := `Demo
