import Lake
open Lake DSL System

/-! VP-X1: Lean 4.36 calls the KaRaMeL-extracted Low* UTF-8 validator (x1/out/Utf8_Low.c, compiled unmodified)
through the hand-written shim c/utf8_shim.c. Utf8/Spec.lean is GENERATED from x1/spec/Utf8.spec. -/

def krmlHome : FilePath := "/home/openclaw/.local/opt/fstar-v2026.11.29/fstar"

def cIncludes : Array String :=
  #["-I", "../out",
    "-I", (krmlHome / "include" / "krml").toString,
    "-I", (krmlHome / "lib" / "krml" / "dist" / "minimal").toString]

def cFlags : Array String := #["-std=gnu17", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror"]

package utf8x1 where
  moreLeancArgs := #["-O3"]

target lowstar.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "Utf8_Low.o"
  let srcJob ← inputTextFile <| pkg.dir / ".." / "out" / "Utf8_Low.c"
  buildO oFile srcJob cIncludes cFlags "gcc"

target shim.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "utf8_shim.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "utf8_shim.c"
  let leanInc := (← getLeanIncludeDir).toString
  buildO oFile srcJob (cIncludes ++ #["-I", leanInc]) cFlags "gcc"

extern_lib libutf8x1 pkg := do
  let objs := #[← shim.o.fetch, ← lowstar.o.fetch]
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "utf8x1") objs

lean_lib Utf8

@[default_target]
lean_exe utf8x1 where
  root := `Main
