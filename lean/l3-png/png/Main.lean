import Png

/-- pngdec IN.png OUT.rgba   -> writes RGBA8 bytes, prints "OK w h" or "ERR <error>".
    pngdec --encode W H IN.rgba OUT.png -> encodes raw RGBA8 with Png.encode.
    pngdec --encode-stored W H IN.rgba OUT.png -> the VP-L3 stored-block encoder (fallback path).
    pngdec --deflate IN.raw OUT.zlib     -> zlib stream from the encoder (prints DYN or STORED).
    pngdec --inflate IN.zlib OUT.raw     -> zlib decompress (limit 2^29) for differential tests.
    Exit code: 0 ok, 2 decode error, 1 usage. All IO lives here; the decoder is pure. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--encode", w, h, inp, outp] =>
    let px ← IO.FS.readBinFile inp
    IO.FS.writeBinFile outp (Png.encode ⟨w.toNat!, h.toNat!, px⟩)
    return 0
  | ["--encode-stored", w, h, inp, outp] =>
    let px ← IO.FS.readBinFile inp
    IO.FS.writeBinFile outp (Png.encodeStored ⟨w.toNat!, h.toNat!, px⟩)
    return 0
  | ["--deflate", inp, outp] =>
    -- zlib stream of raw bytes with the encoder's zlibAuto; reports which path ran
    let X ← IO.FS.readBinFile inp
    match Png.dynZlib X with
    | some D => IO.FS.writeBinFile outp D; IO.println s!"DYN {X.size} {D.size}"; return 0
    | none =>
      let D := Png.zlibStored (Png.storedPieces X)
      IO.FS.writeBinFile outp D; IO.println s!"STORED {X.size} {D.size}"; return 0
  | ["--inflate", inp, outp] =>
    let bs ← IO.FS.readBinFile inp
    match Png.zlibDecompress bs (1 <<< 29) with
    | .ok out => IO.FS.writeBinFile outp out; IO.println s!"OK {out.size}"; return 0
    | .error e => IO.println s!"ERR {repr e}"; return 2
  | [inp, outp] =>
    let bs ← IO.FS.readBinFile inp
    match Png.decode bs with
    | .ok img =>
      IO.FS.writeBinFile outp img.pixels
      IO.println s!"OK {img.width} {img.height}"
      return 0
    | .error e => IO.println s!"ERR {repr e}"; return 2
  | _ => IO.eprintln "usage: pngdec IN.png OUT.rgba | --encode W H IN.rgba OUT.png | --encode-stored W H IN.rgba OUT.png | --deflate IN OUT | --inflate IN OUT"; return 1
