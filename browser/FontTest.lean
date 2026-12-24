import Font
/-! Loader self-test: load both Unifont files in full (every code point wanted) and print the
counts; print one glyph. -/
def main (args : List String) : IO Unit := do
  let bs ← args.mapM (fun a => IO.FS.readBinFile (System.FilePath.mk a))
  let t0 ← IO.monoMsNow
  let (f, ok, bad) := Font.loadHex (fun _ => true) bs
  let t1 ← IO.monoMsNow
  IO.println s!"LOADER files={args.length} glyphs_loaded={ok} bad_lines={bad} distinct_code_points={f.glyphs.size} ms={t1-t0}"
  let (g, c) := f.glyph 'A'
  IO.println s!"U+0041 cols={g.cols} rows={g.nrows} covered={c}"
  for i in List.range 16 do
    IO.println (String.ofList ((List.range g.cols).map fun j => if g.on i j then '#' else '.'))
