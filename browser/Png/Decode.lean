/-
  VP-L3: a pure-Lean PNG decoder with DEFLATE (RFC 1951) and zlib (RFC 1950) underneath.
  Core Lean only: no Mathlib, no FFI, no `@[extern]`, no `implemented_by`, no `unsafe`,
  no `partial` in this file. Every loop is structural recursion on an explicit fuel
  argument; running out of fuel returns an error (it cannot happen on any input, see the
  comment at each fuel site, but the function would stay total even if it did).

  Array access policy (bar 2): reads use `byteAt` / `Array.getD`, which are bounds-checked
  and total (an out-of-range read returns 0). Every such read is preceded by an explicit
  range check that returns a `DecodeError`, so the default is unreachable; the sites are
  listed by `tests/access_sites.sh`. Writes are `push`, `++`, or `ByteArray.set` with a
  proof of `i < size` obtained from an `if h :` test. There is no `!` / `get!` / `set!`.
-/
namespace Png

inductive DecodeError where
  | badSignature
  | truncated (what : String)
  | badChunkLength
  | badCrc (chunkPos : Nat)
  | badHeader (what : String)
  | chunkOrder (what : String)
  | unknownCritical (ty : Nat)
  | missing (what : String)
  | tooLarge (what : String)
  | zlib (what : String)
  | inflate (what : String)
  | badFilter (ft : Nat)
  | badPalette (what : String)
  | outOfFuel (what : String)
  | sizeGuard
  deriving Repr, BEq

/-- Resource caps. A decompression bomb hits `maxInflated` (or the exact size implied by
    IHDR, whichever is smaller) and returns `tooLarge`, never allocating past it. -/
structure Caps where
  maxDim : Nat
  maxPixels : Nat
  maxInflated : Nat
  deriving Repr

def Caps.default : Caps := ⟨32768, 1 <<< 26, 1 <<< 29⟩

/-- Decoded image: `pixels` is RGBA8, row-major, `width * height * 4` bytes. -/
structure Image where
  width : Nat
  height : Nat
  pixels : ByteArray

/-- Bounds-checked, total byte read (0 when out of range). -/
@[inline] def byteAt (bs : ByteArray) (i : Nat) : UInt8 := (bs[i]?).getD 0

/-- Big-endian 32-bit read. -/
def u32 (bs : ByteArray) (i : Nat) : Nat :=
  (byteAt bs i).toNat * 16777216 + (byteAt bs (i+1)).toNat * 65536 +
  (byteAt bs (i+2)).toNat * 256 + (byteAt bs (i+3)).toNat

/-! ## CRC-32 (ISO-HDLC, as PNG) and Adler-32 -/

def crcByte (n : Nat) : UInt32 := go 8 n.toUInt32
where go : Nat → UInt32 → UInt32
  | 0, c => c
  | k+1, c => go k (if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1)

def mkCrcTable : Nat → Array UInt32 → Array UInt32
  | 0, a => a
  | k+1, a => mkCrcTable k (a.push (crcByte a.size))

def crcTable : Array UInt32 := mkCrcTable 256 (Array.emptyWithCapacity 256)

def crcGo (bs : ByteArray) (c : UInt32) (i : Nat) : Nat → UInt32
  | 0 => c
  | n+1 => crcGo bs (crcTable.getD ((c ^^^ (byteAt bs i).toUInt32) &&& 0xFF).toNat (0 : UInt32) ^^^ (c >>> 8)) (i+1) n

/-- CRC-32 of `len` bytes of `bs` starting at `start`. -/
def crc32 (bs : ByteArray) (start len : Nat) : UInt32 := crcGo bs 0xFFFFFFFF start len ^^^ 0xFFFFFFFF

def adlerGo (bs : ByteArray) (a b : UInt32) (i : Nat) : Nat → UInt32 × UInt32
  | 0 => (a, b)
  | n+1 =>
    let a' := (a + (byteAt bs i).toUInt32) % 65521
    adlerGo bs a' ((b + a') % 65521) (i+1) n

def adler32 (bs : ByteArray) : Nat :=
  let (a, b) := adlerGo bs 1 0 0 bs.size
  b.toNat * 65536 + a.toNat

/-! ## Bit reader (LSB-first, as DEFLATE) -/

structure BitState where
  pos : Nat
  buf : UInt32
  cnt : Nat

/-- Load bytes until at least `n` bits are buffered (`n ≤ 16`, `cnt < 8` on entry or
    already enough; at most 3 loads, fuel 4). -/
def fillGo (src : ByteArray) (n : Nat) : Nat → BitState → Except DecodeError BitState
  | 0, s => if s.cnt ≥ n then .ok s else .error (.inflate "bit fill")
  | k+1, s =>
    if s.cnt ≥ n then .ok s
    else if s.pos < src.size then
      fillGo src n k ⟨s.pos + 1, s.buf ||| ((byteAt src s.pos).toUInt32 <<< s.cnt.toUInt32), s.cnt + 8⟩
    else .error (.truncated "deflate stream")

def getBits (src : ByteArray) (s : BitState) (n : Nat) : Except DecodeError (Nat × BitState) :=
  match fillGo src n 4 s with
  | .error e => .error e
  | .ok s => .ok ((s.buf &&& ((1 <<< n.toUInt32) - 1)).toNat, ⟨s.pos, s.buf >>> n.toUInt32, s.cnt - n⟩)

/-- Load whole bytes while fewer than `n` bits are buffered and input remains (no error at EOF). -/
def fillAvail (src : ByteArray) (n : Nat) : Nat → BitState → BitState
  | 0, s => s
  | k+1, s =>
    if s.cnt < n ∧ s.pos < src.size then
      fillAvail src n k ⟨s.pos + 1, s.buf ||| ((byteAt src s.pos).toUInt32 <<< s.cnt.toUInt32), s.cnt + 8⟩
    else s

/-! ## Canonical Huffman tables

  A table has `2^bits` entries indexed by the next `bits` input bits (LSB-first); an entry
  is `(symbol <<< 4) ||| codeLength`, or 0 for "no code". -/

structure HTable where
  bits : Nat
  tab : Array UInt32

def countLens (lens : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, c => c
  | k+1, i, c =>
    let l := lens.getD i 0
    countLens lens k (i+1) (c.modify l (· + 1))

/-- Kraft check. Returns `left` (≥ 0 unused code space at length 15 scale) or none if over-subscribed. -/
def kraft (count : Array Nat) : Nat → Nat → Int → Option Int
  | 0, _, left => some left
  | k+1, len, left =>
    let left := left * 2 - (count.getD len 0 : Int)
    if left < 0 then none else kraft count k (len+1) left

def nextCodes (count : Array Nat) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, a => a
  | k+1, len, code, a =>
    let code := (code + count.getD (len-1) 0) * 2
    nextCodes count k (len+1) code (a.push code)

def revBits (c : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k+1, r => revBits (c / 2) k (r * 2 + c % 2)

def fillEntries (tab : Array UInt32) (e : UInt32) (step : Nat) : Nat → Nat → Array UInt32
  | 0, _ => tab
  | k+1, j => if j < tab.size then fillEntries (tab.setIfInBounds j e) e step k (j + step) else tab

def placeSyms (lens : Array Nat) (bits : Nat) : Nat → Nat → Array Nat → Array UInt32 → Array UInt32
  | 0, _, _, tab => tab
  | k+1, sym, next, tab =>
    let l := lens.getD sym 0
    if l = 0 ∨ l > bits then placeSyms lens bits k (sym+1) next tab
    else
      let code := next.getD l 0
      let r := revBits code l 0
      let e : UInt32 := (sym.toUInt32 <<< 4) ||| l.toUInt32
      let tab := fillEntries tab e (1 <<< l) ((1 <<< bits) >>> l) r
      placeSyms lens bits k (sym+1) (next.modify l (· + 1)) tab

/-- Build a decode table from code lengths (all ≤ 15). `allowIncomplete` follows zlib:
    an incomplete code is accepted only for the literal/length and distance codes, and
    only when it is a single code of length 1 (or empty, for distances). -/
def buildTable (lens : Array Nat) (allowIncomplete : Bool) : Except DecodeError HTable :=
  if lens.any (· > 15) then .error (.inflate "code length > 15") else
  let count := countLens lens lens.size 0 (Array.replicate 16 0)
  let count := count.setIfInBounds 0 0
  let maxLen := (List.range 16).foldl (fun m l => if count.getD l 0 > 0 then l else m) 0
  match kraft count 15 1 1 with
  | none => .error (.inflate "over-subscribed code")
  | some left =>
    if left > 0 ∧ (!allowIncomplete ∨ maxLen > 1) then .error (.inflate "incomplete code") else
    let bits := max maxLen 1
    let next := nextCodes count 15 1 0 #[0]
    -- next[l] = first canonical code of length l (index 1..15)
    let tab := placeSyms lens bits lens.size 0 next (Array.replicate (1 <<< bits) 0)
    .ok ⟨bits, tab⟩

def decodeSym (src : ByteArray) (t : HTable) (s : BitState) : Except DecodeError (Nat × BitState) :=
  let s := fillAvail src t.bits 3 s
  let idx := (s.buf &&& ((1 <<< t.bits.toUInt32) - 1)).toNat
  let e := t.tab.getD idx 0
  let len := (e &&& 15).toNat
  if len = 0 then .error (.inflate "invalid Huffman code")
  else if len > s.cnt then .error (.truncated "deflate stream")
  else .ok ((e >>> 4).toNat, ⟨s.pos, s.buf >>> len.toUInt32, s.cnt - len⟩)

def lenBase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenExtra : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distBase : Array Nat := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
def distExtra : Array Nat := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

def fixedLitLens : Array Nat :=
  (Array.replicate 144 8) ++ (Array.replicate 112 9) ++ (Array.replicate 24 7) ++ (Array.replicate 8 8)

def emptyTable : HTable := ⟨1, #[0, 0]⟩
def fixedLit : HTable := match buildTable fixedLitLens false with | .ok t => t | .error _ => emptyTable
-- 32 codes of length 5 (complete); symbols 30 and 31 are then rejected by `codes`.
def fixedDist : HTable := match buildTable (Array.replicate 32 5) true with | .ok t => t | .error _ => emptyTable

/-- Copy `n` bytes from `dist` back (overlap allowed). Caller checked `1 ≤ dist ≤ out.size`,
    so the read index `out.size - dist` is always in range. -/
def copyBack (out : ByteArray) (dist : Nat) : Nat → ByteArray
  | 0 => out
  | n+1 => copyBack (out.push (byteAt out (out.size - dist))) dist n

/-- Decode literal/length + distance symbols until end-of-block. Fuel: every non-EOB
    iteration adds ≥ 1 byte and output is capped at `limit`, so `limit + 1` suffices. -/
def codes (src : ByteArray) (limit : Nat) (lt dt : HTable) :
    Nat → BitState → ByteArray → Except DecodeError (ByteArray × BitState)
  | 0, _, _ => .error (.outOfFuel "codes")
  | f+1, s, out =>
    match decodeSym src lt s with
    | .error e => .error e
    | .ok (sym, s) =>
      if sym < 256 then
        if out.size ≥ limit then .error (.tooLarge "inflated data exceeds limit")
        else codes src limit lt dt f s (out.push sym.toUInt8)
      else if sym = 256 then .ok (out, s)
      else
        let i := sym - 257
        if i ≥ 29 then .error (.inflate "bad length symbol") else
        match getBits src s (lenExtra.getD i 0) with
        | .error e => .error e
        | .ok (eb, s) =>
          let len := lenBase.getD i 0 + eb
          match decodeSym src dt s with
          | .error e => .error e
          | .ok (dsym, s) =>
            if dsym ≥ 30 then .error (.inflate "bad distance symbol") else
            match getBits src s (distExtra.getD dsym 0) with
            | .error e => .error e
            | .ok (db, s) =>
              let dist := distBase.getD dsym 0 + db
              if dist > out.size then .error (.inflate "distance too far back")
              else if out.size + len > limit then .error (.tooLarge "inflated data exceeds limit")
              else codes src limit lt dt f s (copyBack out dist len)

/-- Code-length alphabet order. -/
def clOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def readCLens (src : ByteArray) : Nat → Nat → BitState → Array Nat → Except DecodeError (Array Nat × BitState)
  | 0, _, s, a => .ok (a, s)
  | k+1, i, s, a =>
    match getBits src s 3 with
    | .error e => .error e
    | .ok (v, s) => readCLens src k (i+1) s (a.setIfInBounds (clOrder.getD i 0) v)

def pushN (a : Array Nat) (v : Nat) : Nat → Array Nat
  | 0 => a
  | k+1 => pushN (a.push v) v k

/-- Read `total` literal/length + distance code lengths. Fuel: each step pushes ≥ 1 length. -/
def readLens (src : ByteArray) (clt : HTable) (total : Nat) :
    Nat → BitState → Array Nat → Except DecodeError (Array Nat × BitState)
  | 0, _, _ => .error (.outOfFuel "readLens")
  | f+1, s, a =>
    if a.size ≥ total then .ok (a, s) else
    match decodeSym src clt s with
    | .error e => .error e
    | .ok (sym, s) =>
      if sym < 16 then readLens src clt total f s (a.push sym)
      else
        let (extraBits, base, useprev) :=
          if sym = 16 then (2, 3, true) else if sym = 17 then (3, 3, false) else (7, 11, false)
        if useprev ∧ a.size = 0 then .error (.inflate "repeat with no previous length") else
        match getBits src s extraBits with
        | .error e => .error e
        | .ok (x, s) =>
          let rep := base + x
          if a.size + rep > total then .error (.inflate "too many code lengths") else
          let v := if useprev then a.getD (a.size - 1) 0 else 0
          readLens src clt total f s (pushN a v rep)

def readDynamic (src : ByteArray) (s : BitState) : Except DecodeError (HTable × HTable × BitState) := do
  let (hlit, s) ← getBits src s 5
  let (hdist, s) ← getBits src s 5
  let (hclen, s) ← getBits src s 4
  let nlit := hlit + 257
  let ndist := hdist + 1
  if nlit > 286 ∨ ndist > 30 then throw (.inflate "bad HLIT/HDIST")
  let (cl, s) ← readCLens src (hclen + 4) 0 s (Array.replicate 19 0)
  let clt ← buildTable cl false
  let (lens, s) ← readLens src clt (nlit + ndist) (nlit + ndist + 1) s (Array.emptyWithCapacity (nlit + ndist))
  if lens.getD 256 0 = 0 then throw (.inflate "no end-of-block code")
  let lt ← buildTable (lens.extract 0 nlit) true
  let dt ← buildTable (lens.extract nlit (nlit + ndist)) true
  return (lt, dt, s)

/-- Stored block: drop to the byte boundary (rewinding whole buffered bytes), then copy. -/
def stored (src : ByteArray) (limit : Nat) (s : BitState) (out : ByteArray) :
    Except DecodeError (ByteArray × BitState) :=
  let p := s.pos - s.cnt / 8
  if p + 4 > src.size then .error (.truncated "stored block header") else
  let len := (byteAt src p).toNat + (byteAt src (p+1)).toNat * 256
  let nlen := (byteAt src (p+2)).toNat + (byteAt src (p+3)).toNat * 256
  if len + nlen ≠ 65535 then .error (.inflate "stored LEN/NLEN mismatch")
  else if p + 4 + len > src.size then .error (.truncated "stored block data")
  else if out.size + len > limit then .error (.tooLarge "inflated data exceeds limit")
  else .ok (out ++ src.extract (p+4) (p+4+len), ⟨p + 4 + len, 0, 0⟩)

/-- Block loop. Fuel: every block consumes ≥ 3 input bits, so `8 * src.size + 8` suffices. -/
def blocks (src : ByteArray) (limit : Nat) :
    Nat → BitState → ByteArray → Except DecodeError (ByteArray × BitState)
  | 0, _, _ => .error (.outOfFuel "blocks")
  | f+1, s, out =>
    match getBits src s 1 with
    | .error e => .error e
    | .ok (bfinal, s) =>
    match getBits src s 2 with
    | .error e => .error e
    | .ok (btype, s) =>
    let r :=
      if btype = 0 then stored src limit s out
      else if btype = 1 then codes src limit fixedLit fixedDist (limit - out.size + 1) s out
      else if btype = 2 then
        match readDynamic src s with
        | .error e => .error e
        | .ok (lt, dt, s) => codes src limit lt dt (limit - out.size + 1) s out
      else .error (.inflate "reserved block type")
    match r with
    | .error e => .error e
    | .ok (out, s) => if bfinal = 1 then .ok (out, s) else blocks src limit f s out

/-- Raw DEFLATE from byte `start`; returns the output and the byte position after the stream. -/
def inflateRaw (src : ByteArray) (start limit : Nat) : Except DecodeError (ByteArray × Nat) :=
  match blocks src limit (8 * src.size + 8) ⟨start, 0, 0⟩ ByteArray.empty with
  | .error e => .error e
  | .ok (out, s) => .ok (out, s.pos - s.cnt / 8)

/-- zlib (RFC 1950): header check, raw inflate, Adler-32 check. -/
def zlibDecompress (src : ByteArray) (limit : Nat) : Except DecodeError ByteArray :=
  if src.size < 2 then .error (.zlib "short stream") else
  let cmf := (byteAt src 0).toNat
  let flg := (byteAt src 1).toNat
  if cmf % 16 ≠ 8 then .error (.zlib "compression method not 8")
  else if cmf / 16 > 7 then .error (.zlib "window size > 32K")
  else if (cmf * 256 + flg) % 31 ≠ 0 then .error (.zlib "header check")
  else if flg / 32 % 2 = 1 then .error (.zlib "preset dictionary")
  else
    match inflateRaw src 2 limit with
    | .error e => .error e
    | .ok (out, p) =>
      if p + 4 > src.size then .error (.truncated "adler-32")
      else if adler32 out ≠ u32 src p then .error (.zlib "adler-32 mismatch")
      else .ok out

/-! ## PNG chunks -/

structure Header where
  width : Nat
  height : Nat
  depth : Nat
  ctype : Nat
  interlace : Nat

def channels : Nat → Nat
  | 0 => 1 | 2 => 3 | 3 => 1 | 4 => 2 | 6 => 4 | _ => 0

def validDepth (ct d : Nat) : Bool :=
  match ct with
  | 0 => d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16
  | 3 => d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8
  | 2 | 4 | 6 => d = 8 ∨ d = 16
  | _ => false

def tyIHDR : Nat := 0x49484452
def tyPLTE : Nat := 0x504C5445
def tyIDAT : Nat := 0x49444154
def tyIEND : Nat := 0x49454E44
def tytRNS : Nat := 0x74524E53

def parseIHDR (caps : Caps) (d : ByteArray) : Except DecodeError Header :=
  if d.size ≠ 13 then .error (.badHeader "IHDR length") else
  let w := u32 d 0
  let h := u32 d 4
  let depth := (byteAt d 8).toNat
  let ct := (byteAt d 9).toNat
  if w = 0 ∨ h = 0 ∨ w ≥ 2147483648 ∨ h ≥ 2147483648 then .error (.badHeader "dimension")
  else if w > caps.maxDim ∨ h > caps.maxDim ∨ w * h > caps.maxPixels then .error (.tooLarge "dimensions over cap")
  else if !validDepth ct depth then .error (.badHeader "colour type / bit depth")
  else if byteAt d 10 ≠ 0 ∨ byteAt d 11 ≠ 0 then .error (.badHeader "compression/filter method")
  else if byteAt d 12 > 1 then .error (.badHeader "interlace method")
  else .ok ⟨w, h, depth, ct, (byteAt d 12).toNat⟩

structure PState where
  hdr : Option Header
  plte : Option ByteArray
  trns : Option ByteArray
  idat : ByteArray

def isCritical (ty : Nat) : Bool := (ty / 16777216) / 32 % 2 = 0

def handleChunk (caps : Caps) (st : PState) (ty : Nat) (data : ByteArray) : Except DecodeError PState :=
  if ty = tyIHDR then
    match st.hdr with
    | some _ => .error (.chunkOrder "duplicate IHDR")
    | none =>
      match parseIHDR caps data with
      | .error e => .error e
      | .ok h => .ok { st with hdr := some h }
  else match st.hdr with
  | none => .error (.chunkOrder "first chunk is not IHDR")
  | some h =>
    if ty = tyIDAT then .ok { st with idat := st.idat ++ data }
    else if ty = tyPLTE then
      if st.idat.size > 0 then .error (.chunkOrder "PLTE after IDAT")
      else if data.size % 3 ≠ 0 ∨ data.size = 0 ∨ data.size > 768 then .error (.badPalette "PLTE length")
      else if h.ctype = 0 ∨ h.ctype = 4 then .error (.badPalette "PLTE in greyscale image")
      else .ok { st with plte := some data }
    else if ty = tytRNS then .ok { st with trns := some data }
    else if isCritical ty then .error (.unknownCritical ty)
    else .ok st

/-- One chunk at byte `p`: `inl st` at IEND, `inr (next, st)` otherwise. (Split out of the
    loop so that the loop's equation lemma stays small for the kernel.) -/
def chunkStep (caps : Caps) (bs : ByteArray) (p : Nat) (st : PState) :
    Except DecodeError (PState ⊕ (Nat × PState)) :=
  if p + 12 > bs.size then .error (.truncated "chunk header")
  else
    let len := u32 bs p
    if len ≥ 2147483648 then .error .badChunkLength
    else if p + 12 + len > bs.size then .error (.truncated "chunk data")
    else if (crc32 bs (p+4) (len+4)).toNat ≠ u32 bs (p+8+len) then .error (.badCrc p)
    else
      let ty := u32 bs (p+4)
      if ty = tyIEND then .ok (.inl st)
      else
        match handleChunk caps st ty (bs.extract (p+8) (p+8+len)) with
        | .error e => .error e
        | .ok st => .ok (.inr (p+12+len, st))

/-- Walk the chunks from byte `p`. Fuel: every chunk is ≥ 12 bytes, so `size` suffices. -/
def chunkLoop (caps : Caps) (bs : ByteArray) : Nat → Nat → PState → Except DecodeError PState
  | 0, _, _ => .error (.outOfFuel "chunks")
  | f+1, p, st =>
    match chunkStep caps bs p st with
    | .error e => .error e
    | .ok (.inl st) => .ok st
    | .ok (.inr (p', st')) => chunkLoop caps bs f p' st'

def pngSig : ByteArray := ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

def sigOk (bs : ByteArray) : Bool :=
  byteAt bs 0 == 137 && byteAt bs 1 == 80 && byteAt bs 2 == 78 && byteAt bs 3 == 71 &&
  byteAt bs 4 == 13 && byteAt bs 5 == 10 && byteAt bs 6 == 26 && byteAt bs 7 == 10

/-! ## Scanlines -/

def rowBytes (h : Header) (w : Nat) : Nat := (w * channels h.ctype * h.depth + 7) / 8
def bppOf (h : Header) : Nat := max 1 (channels h.ctype * h.depth / 8)

/-- Pass geometry `(x0, y0, dx, dy)`; non-interlaced images use the single pass `(0,0,1,1)`. -/
def adam7 : List (Nat × Nat × Nat × Nat) :=
  [(0,0,8,8), (4,0,8,8), (0,4,4,8), (2,0,4,4), (0,2,2,4), (1,0,2,2), (0,1,1,2)]

def passDim (n x0 dx : Nat) : Nat := if n > x0 then (n - x0 + dx - 1) / dx else 0

def passes (h : Header) : List (Nat × Nat × Nat × Nat) :=
  if h.interlace = 0 then [(0,0,1,1)] else adam7

def passRaw (h : Header) (pw ph : Nat) : Nat := if pw = 0 ∨ ph = 0 then 0 else ph * (1 + rowBytes h pw)

def rawSize (h : Header) : Nat :=
  (passes h).foldl (fun acc (x0, y0, dx, dy) =>
    acc + passRaw h (passDim h.width x0 dx) (passDim h.height y0 dy)) 0

@[inline] def paeth (a b c : Nat) : Nat :=
  let p : Int := (a : Int) + b - c
  let pa := (p - a).natAbs
  let pb := (p - b).natAbs
  let pc := (p - c).natAbs
  if pa ≤ pb ∧ pa ≤ pc then a else if pb ≤ pc then b else c

/-- Reconstruct one filtered row byte by byte (filters 1-4); `cur` = start of this row in
    `out`, previous row (if any) at `cur - rb`. All reads are in range: `cur + x - bpp`
    and `cur - rb + x` are below `out.size` by construction, and `p + 1 + x < raw.size`
    was checked by the caller. -/
def unfilterRow (raw : ByteArray) (p rb bpp cur : Nat) (first : Bool) (ft : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | k+1, x, out =>
    let r := (byteAt raw (p + 1 + x)).toNat
    let a := if x ≥ bpp then (byteAt out (cur + x - bpp)).toNat else 0
    let b := if first then 0 else (byteAt out (cur - rb + x)).toNat
    let c := if x ≥ bpp ∧ !first then (byteAt out (cur - rb + x - bpp)).toNat else 0
    let v := match ft with
      | 1 => r + a
      | 2 => r + b
      | 3 => r + (a + b) / 2
      | _ => r + paeth a b c
    unfilterRow raw p rb bpp cur first ft k (x+1) (out.push v.toUInt8)

/-- Undo filtering for `n` rows of `rb` bytes starting at raw offset `p`. -/
def unfilterRows (raw : ByteArray) (rb bpp : Nat) : Nat → Nat → Bool → ByteArray → Except DecodeError ByteArray
  | 0, _, _, out => .ok out
  | n+1, p, first, out =>
    if p + 1 + rb > raw.size then .error (.truncated "scanline")
    else
      let ft := (byteAt raw p).toNat
      if ft = 0 then unfilterRows raw rb bpp n (p + 1 + rb) false (out ++ raw.extract (p+1) (p+1+rb))
      else if ft ≤ 4 then
        unfilterRows raw rb bpp n (p + 1 + rb) false (unfilterRow raw p rb bpp out.size first ft rb 0 out)
      else .error (.badFilter ft)

/-! ## Samples to RGBA8 -/

/-- Raw sample `c` of pixel `x` in a row starting at `base` (native bit depth). -/
def sample (buf : ByteArray) (h : Header) (base x c : Nat) : Nat :=
  let ch := channels h.ctype
  if h.depth = 8 then (byteAt buf (base + x * ch + c)).toNat
  else if h.depth = 16 then
    let i := base + 2 * (x * ch + c)
    (byteAt buf i).toNat * 256 + (byteAt buf (i+1)).toNat
  else
    let bit := x * h.depth
    let byte := (byteAt buf (base + bit / 8)).toNat
    let shift := 8 - h.depth - bit % 8
    (byte >>> shift) % (1 <<< h.depth)

def to8 (h : Header) (v : Nat) : Nat :=
  if h.depth = 16 then v / 256
  else if h.depth = 8 then v
  else v * 255 / ((1 <<< h.depth) - 1)

def be16 (d : ByteArray) (i : Nat) : Nat := (byteAt d i).toNat * 256 + (byteAt d (i+1)).toNat

def push4 (out : ByteArray) (r g b a : Nat) : ByteArray :=
  (((out.push r.toUInt8).push g.toUInt8).push b.toUInt8).push a.toUInt8

/-- Convert one pixel to RGBA8. -/
def pixel (h : Header) (plte trns : Option ByteArray) (buf : ByteArray) (base x : Nat)
    (out : ByteArray) : Except DecodeError ByteArray :=
  let s := fun c => sample buf h base x c
  match h.ctype with
  | 0 =>
    let v := s 0
    let a := match trns with
      | some t => if t.size ≥ 2 ∧ be16 t 0 = v then 0 else 255
      | none => 255
    .ok (push4 out (to8 h v) (to8 h v) (to8 h v) a)
  | 2 =>
    let r := s 0; let g := s 1; let b := s 2
    let a := match trns with
      | some t => if t.size ≥ 6 ∧ be16 t 0 = r ∧ be16 t 2 = g ∧ be16 t 4 = b then 0 else 255
      | none => 255
    .ok (push4 out (to8 h r) (to8 h g) (to8 h b) a)
  | 3 =>
    let i := s 0
    match plte with
    | none => .error (.missing "PLTE")
    | some p =>
      if 3 * i + 3 > p.size then .error (.badPalette "index out of range")
      else
        let a := match trns with
          | some t => if i < t.size then (byteAt t i).toNat else 255
          | none => 255
        .ok (push4 out (byteAt p (3*i)).toNat (byteAt p (3*i+1)).toNat (byteAt p (3*i+2)).toNat a)
  | 4 => .ok (push4 out (to8 h (s 0)) (to8 h (s 0)) (to8 h (s 0)) (to8 h (s 1)))
  | _ => .ok (push4 out (to8 h (s 0)) (to8 h (s 1)) (to8 h (s 2)) (to8 h (s 3)))

def pixelsRow (h : Header) (plte trns : Option ByteArray) (buf : ByteArray) (base : Nat) :
    Nat → Nat → ByteArray → Except DecodeError ByteArray
  | 0, _, out => .ok out
  | k+1, x, out =>
    match pixel h plte trns buf base x out with
    | .error e => .error e
    | .ok out => pixelsRow h plte trns buf base k (x+1) out

def pixelsRows (h : Header) (plte trns : Option ByteArray) (buf : ByteArray) (pw rb : Nat) :
    Nat → Nat → ByteArray → Except DecodeError ByteArray
  | 0, _, out => .ok out
  | k+1, y, out =>
    match pixelsRow h plte trns buf (y * rb) pw 0 out with
    | .error e => .error e
    | .ok out => pixelsRows h plte trns buf pw rb k (y+1) out

/-- Unfiltered pass buffer → RGBA8 rows. RGBA8 input is already the output format. -/
def toRGBA (h : Header) (plte trns : Option ByteArray) (buf : ByteArray) (pw ph : Nat) :
    Except DecodeError ByteArray :=
  if h.ctype = 6 ∧ h.depth = 8 then .ok buf
  else pixelsRows h plte trns buf pw (rowBytes h pw) ph 0 (ByteArray.emptyWithCapacity (pw * ph * 4))

def zeros : Nat → ByteArray → ByteArray
  | 0, b => b
  | k+1, b => zeros k (b.push 0)

/-- Write 4 bytes at `i` if in range (checked `ByteArray.set`; out of range leaves `dst` unchanged). -/
def set4 (dst : ByteArray) (i : Nat) (src : ByteArray) (j : Nat) : ByteArray :=
  let put := fun (d : ByteArray) (k : Nat) =>
    if hk : i + k < d.size then d.set (i + k) (byteAt src (j + k)) hk else d
  put (put (put (put dst 0) 1) 2) 3

def scatterRow (w : Nat) (x0 dx yy : Nat) (src : ByteArray) (rowStart : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, dst => dst
  | k+1, px, dst =>
    scatterRow w x0 dx yy src rowStart k (px+1) (set4 dst ((yy * w + x0 + px * dx) * 4) src (rowStart + px * 4))

def scatter (w : Nat) (x0 y0 dx dy pw : Nat) (src : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, dst => dst
  | k+1, py, dst => scatter w x0 y0 dx dy pw src k (py+1) (scatterRow w x0 dx (y0 + py * dy) src (py * pw * 4) pw 0 dst)

/-- Decode each Adam7 pass and scatter it into the full image. -/
def decodePasses (h : Header) (plte trns : Option ByteArray) (raw : ByteArray) :
    List (Nat × Nat × Nat × Nat) → Nat → ByteArray → Except DecodeError ByteArray
  | [], _, dst => .ok dst
  | (x0, y0, dx, dy) :: ps, p, dst =>
    let pw := passDim h.width x0 dx
    let ph := passDim h.height y0 dy
    if pw = 0 ∨ ph = 0 then decodePasses h plte trns raw ps p dst else
    let rb := rowBytes h pw
    match unfilterRows raw rb (bppOf h) ph p true (ByteArray.emptyWithCapacity (ph * rb)) with
    | .error e => .error e
    | .ok buf =>
      match toRGBA h plte trns buf pw ph with
      | .error e => .error e
      | .ok rgba => decodePasses h plte trns raw ps (p + ph * (1 + rb)) (scatter h.width x0 y0 dx dy pw rgba ph 0 dst)

/-- Everything up to the final size guard. -/
def decodeRaw (caps : Caps) (bs : ByteArray) : Except DecodeError (Nat × Nat × ByteArray) :=
  if bs.size < 8 ∨ !sigOk bs then .error .badSignature else
  match chunkLoop caps bs bs.size 8 ⟨none, none, none, ByteArray.empty⟩ with
  | .error e => .error e
  | .ok st =>
  match st.hdr with
  | none => .error (.missing "IHDR")
  | some h =>
  if h.ctype = 3 ∧ st.plte.isNone then .error (.missing "PLTE") else
  if st.idat.size = 0 then .error (.missing "IDAT") else
  let expected := rawSize h
  if expected > caps.maxInflated then .error (.tooLarge "image data over cap") else
  match zlibDecompress st.idat expected with
  | .error e => .error e
  | .ok raw =>
  if raw.size ≠ expected then .error (.truncated "image data") else
  if h.interlace = 0 then
    match unfilterRows raw (rowBytes h h.width) (bppOf h) h.height 0 true
        (ByteArray.emptyWithCapacity (h.height * rowBytes h h.width)) with
    | .error e => .error e
    | .ok buf =>
      match toRGBA h st.plte st.trns buf h.width h.height with
      | .error e => .error e
      | .ok px => .ok (h.width, h.height, px)
  else
    match decodePasses h st.plte st.trns raw adam7 0 (zeros (h.width * h.height * 4) (ByteArray.emptyWithCapacity (h.width * h.height * 4))) with
    | .error e => .error e
    | .ok px => .ok (h.width, h.height, px)

/-- The final size guard: the theorem `decode_size` rests on it; the conformance run
    counts how often it fires (`sizeGuard`). -/
def finish (r : Nat × Nat × ByteArray) : Except DecodeError Image :=
  if r.2.2.size = r.1 * r.2.1 * 4 then .ok ⟨r.1, r.2.1, r.2.2⟩ else .error .sizeGuard

def decodeWith (caps : Caps) (bs : ByteArray) : Except DecodeError Image :=
  match decodeRaw caps bs with
  | .error e => .error e
  | .ok r => finish r

/-- The decoder, with the default caps (32768 px per side, 2^26 pixels, 2^29 inflated bytes). -/
def decode (bs : ByteArray) : Except DecodeError Image := decodeWith Caps.default bs

end Png
