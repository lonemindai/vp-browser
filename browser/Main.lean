import Layout.Dom

/-! `vpb3 FILE` : render FILE (HTML, or XHTML if the name ends in .xht/.xhtml) at viewport
width 800 and print the display list:
  CANVAS color
  RECT x y w h color        (painted in order)
  UNSUPPORTED detail        (out-of-subset input that was met; rendering is still defined)
  HEIGHT h
Font: GNU Unifont 18.0.02 `.hex` (plane 0 file and planes 1-14 file), read from
`$VPB3_FONT_DIR` if set, else from `<exe dir>/../../../fonts/`. An unreadable font file is a
defined result: its glyphs are missing, drawn as the notdef box, and UNSUPPORTED lines say so. -/

/-- Read the two Unifont files. Missing or unreadable files are a defined result (reported;
their glyphs are drawn as the notdef box). -/
def readFonts : IO (List ByteArray × List String) := do
  let dir ← match (← IO.getEnv "VPB3_FONT_DIR") with
    | some d => pure (System.FilePath.mk d)
    | none => do
      let app ← IO.appPath
      pure ((app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)).getD "." / "fonts")
  let mut bs : List ByteArray := []
  let mut notes : List String := []
  for f in ["unifont-18.0.02.hex", "unifont_upper-18.0.02.hex"] do
    let p := dir / f
    try
      bs := bs ++ [← IO.FS.readBinFile p]
    catch _ =>
      notes := notes ++ [s!"font file {p} unreadable (its glyphs are drawn as the notdef box)"]
  return (bs, notes)

def hex6 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 (n % 0x1000000))
  String.ofList (List.replicate (6 - s.length) '0') ++ s

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    -- Bytes that are not valid UTF-8 get a defined result: every byte >= 0x80 becomes U+FFFD
    -- (ASCII bytes kept) and one UNSUPPORTED line is printed.
    let bytes ← IO.FS.readBinFile path
    let (src, badUtf8) := match String.fromUTF8? bytes with
      | some s => (s, false)
      | none => (String.ofList (bytes.data.toList.map fun (b : UInt8) =>
          if b.toNat < 0x80 then Char.ofNat b.toNat else '\uFFFD'), true)
    let xml := path.endsWith ".xht" || path.endsWith ".xhtml"
    let (fontBytes, fnotes) ← readFonts
    let o := Dom.render (fun want => (Font.loadHex want fontBytes).1) xml src
    let out ← IO.getStdout
    out.putStrLn s!"CANVAS {hex6 o.canvas}"
    for c in o.cmds do
      match c with
      | .rect x y w h col => if w > 0 && h > 0 then out.putStrLn s!"RECT {x} {y} {w} {h} {hex6 col}"
    for n in fnotes do out.putStrLn s!"UNSUPPORTED {n}"
    if badUtf8 then out.putStrLn "UNSUPPORTED input bytes not valid UTF-8 (bytes >= 0x80 read as U+FFFD)"
    for n in o.notes.eraseDups do
      out.putStrLn s!"UNSUPPORTED {n}"
    out.putStrLn s!"HEIGHT {o.height}"
    return 0
  | _ =>
    IO.eprintln "usage: vpb3 FILE"
    return 2
