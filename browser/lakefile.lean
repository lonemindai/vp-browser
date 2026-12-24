import Lake
open Lake DSL System

/-! VP-B5: the VP-B3 engine (Html, Css, Font, Layout; only Layout/Dom.lean changed, for link
tags and the image atom), the VP-L3 PNG decoder (Png/Decode.lean, vendored byte-identical),
hit-testing and frames with images (Nav), and the VP-B4 window shim (one image record type
added). `shim/vpshim.c` is the only C; it is compiled against the SDL 2.30.0 headers
(libsdl2-dev 2.30.0+dfsg-1ubuntu3.1, unpacked under ~/.local/opt/sdl2-dev-2.30.0) and linked
against the system libSDL2-2.0.so.0 of the same version. -/

def sdlInc : FilePath := "/home/openclaw/.local/opt/sdl2-dev-2.30.0/root/usr/include"

def cFlags : Array String := #["-fPIC", "-O2", "-Wall", "-Wextra", "-Werror", "-std=c11"]

package browser where
  moreLeancArgs := #["-O3"]
  moreLinkArgs := #["/usr/lib/x86_64-linux-gnu/libSDL2-2.0.so.0"]

target vpshim.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "vpshim.o"
  let srcJob ← inputTextFile <| pkg.dir / "shim" / "vpshim.c"
  let leanInc := (← getLeanIncludeDir).toString
  buildO oFile srcJob #["-I", leanInc, "-I", sdlInc.toString,
    "-I", (sdlInc / "x86_64-linux-gnu").toString] cFlags "gcc"

extern_lib libvpshim pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "vpshim") #[← vpshim.o.fetch]

lean_lib Html
lean_lib Css
lean_lib Font
lean_lib Layout
lean_lib Shim
lean_lib Png
lean_lib Nav

@[default_target]
lean_exe vpb9 where
  root := `Window

lean_exe vpb3 where
  root := `Main
