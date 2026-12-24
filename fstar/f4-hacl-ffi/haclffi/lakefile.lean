import Lake
open Lake DSL System

/-! VP-F4: Lean 4.36 -> HACL* (hacl-star f557259, dist/gcc-compatible, portable C) via @[extern].
The HACL* C is compiled unmodified from ~/.local/opt/hacl-star; c/hacl_shim.c is the only hand-written C.
Sha256/ is a byte-identical copy of the VP-L1 pure-Lean SHA-256 (cross-check source, evidence/vp_l1_copy_sha.txt). -/

def haclDist : FilePath := "/home/openclaw/.local/opt/hacl-star/dist"

def cIncludes : Array String :=
  #["-I", (haclDist / "gcc-compatible").toString,
    "-I", (haclDist / "karamel" / "include").toString,
    "-I", (haclDist / "karamel" / "krmllib" / "dist" / "minimal").toString]

def cFlags : Array String := #["-fPIC", "-O2", "-Wall", "-Wextra", "-Werror"]

def haclSrcs : Array String :=
  #["Hacl_Hash_SHA2.c", "Hacl_AEAD_Chacha20Poly1305.c", "Hacl_Chacha20.c", "Hacl_MAC_Poly1305.c"]

package haclffi where
  moreLeancArgs := #["-O3"]

def haclObj (pkg : Package) (src : String) : FetchM (Job FilePath) := do
  let oFile := pkg.buildDir / "c" / (src.replace ".c" ".o")
  let srcJob ← inputTextFile <| haclDist / "gcc-compatible" / src
  buildO oFile srcJob cIncludes cFlags "gcc"

target shim.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "hacl_shim.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "hacl_shim.c"
  let leanInc := (← getLeanIncludeDir).toString
  buildO oFile srcJob (cIncludes ++ #["-I", leanInc]) cFlags "gcc"

extern_lib libhaclffi pkg := do
  let mut objs := #[← shim.o.fetch]
  for s in haclSrcs do
    objs := objs.push (← haclObj pkg s)
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "haclffi") objs

lean_lib Sha256
lean_lib Hacl

@[default_target]
lean_exe haclffi where
  root := `Main

/-- Control C6 only: the shim guard aborts on a 31-byte key (not part of the program of record). -/
lean_exe haclffi_panic_key where
  root := `PanicKey
