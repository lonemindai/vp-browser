/-
  VP-F3 bar 4: run VP-L3's Lean CRC-32 (`Png.crc32`, copied verbatim into CrcX/Crc.lean) on the
  same test set the C harness checked against zlib (vectors.bin, written by harness/test_zlib gen).
  vectors.bin, little-endian: "CRCVEC01", u32 count, then per vector: u32 len, len bytes, u32 zlib crc.
  The CRC of each vector is computed in place on the file's bytes, `Png.crc32 file start len`,
  and compared with the zlib value stored next to it.
  usage: crccheck <vectors.bin>           exit 0 iff 0 mismatches
         crccheck --bench <MiB> <reps>    speed of Png.crc32 on pseudo-random bytes
-/
import CrcX

def le32 (bs : ByteArray) (i : Nat) : Nat :=
  (Png.byteAt bs i).toNat + (Png.byteAt bs (i+1)).toNat * 256 +
  (Png.byteAt bs (i+2)).toNat * 65536 + (Png.byteAt bs (i+3)).toNat * 16777216

def hex8 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n) |>.toUpper
  "".pushn '0' (8 - s.length) ++ s

/-- walk the file: (vectors, bytes, mismatches); fuel = count, one step per vector -/
def walk (bs : ByteArray) : Nat → Nat → Nat → Nat → Nat → IO (Nat × Nat × Nat)
  | 0, _, v, b, m => pure (v, b, m)
  | k+1, pos, v, b, m => do
    let len := le32 bs pos
    let start := pos + 4
    if start + len + 4 > bs.size then
      throw (IO.userError s!"truncated file at vector {v}")
    let want := le32 bs (start + len)
    let got := (Png.crc32 bs start len).toNat
    let m' ← if got == want then pure m else do
      if m < 20 then IO.eprintln s!"MISMATCH vector {v} (len {len}): Lean {hex8 got} zlib {hex8 want}"
      pure (m + 1)
    if v == 0 then IO.println s!"vector 0 (len {len}): Lean {hex8 got}, zlib {hex8 want}"
    if v == 1 then IO.println s!"vector 1 (len {len}): Lean {hex8 got}, zlib {hex8 want}"
    walk bs k (start + len + 4) (v + 1) (b + len) m'

/-- pseudo-random bytes (xorshift32), built by push -/
def randBytes : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, a => a
  | n+1, x, a =>
    let x := x ^^^ (x <<< 13)
    let x := x ^^^ (x >>> 17)
    let x := x ^^^ (x <<< 5)
    randBytes n x (a.push x.toUInt8)

def bench (mib reps : Nat) : IO UInt32 := do
  let n := mib * 1048576
  let bs := randBytes n 2463534242 (ByteArray.emptyWithCapacity n)
  let mut best : Nat := 0
  let mut r : UInt32 := 0
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    r := Png.crc32 bs 0 bs.size
    let t1 ← IO.monoNanosNow
    if i == 0 || t1 - t0 < best then best := t1 - t0
  let secs := Float.ofNat best / 1e9
  IO.println s!"bench {mib} MiB best of {reps}: Lean Png.crc32 {Float.ofNat n / secs / 1e6} MB/s ({secs} s), crc {hex8 r.toNat}"
  pure r

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--bench", m, r] =>
    let _ ← bench m.toNat! r.toNat!
    pure 0
  | [path] =>
    let bs ← IO.FS.readBinFile path
    let magic := String.fromUTF8! (bs.extract 0 8)
    if magic != "CRCVEC01" then throw (IO.userError "bad magic")
    let count := le32 bs 8
    let t0 ← IO.monoNanosNow
    let (v, b, m) ← walk bs count 12 0 0 0
    let t1 ← IO.monoNanosNow
    IO.println s!"Lean Png.crc32 (VP-L3, verbatim copy) on {path}: {v} of {count} vectors, {b} bytes, {Float.ofNat (t1 - t0) / 1e9} s; file fully read: {12 + 8 * v + b == bs.size}"
    IO.println s!"mismatches vs zlib: {m}"
    pure (if m == 0 && v == count && 12 + 8 * v + b == bs.size then 0 else 1)
  | _ => do IO.eprintln "usage: crccheck <vectors.bin> | --bench <MiB> <reps>"; pure 2
