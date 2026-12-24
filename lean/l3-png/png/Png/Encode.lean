/-
  PNG encoder: RGBA8, colour type 6, depth 8, no interlace, filter 0 on every row. `encode` (VP-L3 follow-up F1)
  writes one dynamic-Huffman DEFLATE block (LZ77 + code-length trees, `zlibAuto`/`dynZlib` below) when its runtime checks
  pass, else falls back to VP-L3's stored blocks (`encodeStored`/`zlibStored`, pieces of at most 65535 bytes + empty final block).
-/
import Png.Decode

namespace Png

/-- Big-endian 4 bytes. -/
def be32 (v : Nat) : ByteArray :=
  ⟨#[(v / 16777216 % 256).toUInt8, (v / 65536 % 256).toUInt8, (v / 256 % 256).toUInt8, (v % 256).toUInt8]⟩

def chunk (ty : ByteArray) (d : ByteArray) : ByteArray :=
  be32 d.size ++ (ty ++ d) ++ be32 (crc32 (ty ++ d) 0 (ty ++ d).size).toNat

def cat : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ cat bs

/-- Stored-block header: BFINAL/BTYPE byte (`fin` = 0 or 1, BTYPE 00), LEN, NLEN (little-endian). -/
def blockHdr (fin : UInt8) (n : Nat) : ByteArray :=
  ⟨#[fin, (n % 256).toUInt8, (n / 256 % 256).toUInt8, ((65535 - n) % 256).toUInt8, ((65535 - n) / 256 % 256).toUInt8]⟩

/-- One non-final stored block carrying `d` (caller keeps `d.size < 65536`). -/
def storedBlock (d : ByteArray) : ByteArray := blockHdr 0 d.size ++ d

/-- The final, empty stored block: bytes 1 0 0 255 255. -/
def finalEmpty : ByteArray := blockHdr 1 0

def storedBlocks : List ByteArray → ByteArray
  | [] => finalEmpty
  | b :: bs => storedBlock b ++ storedBlocks bs

def zlibStored (rows : List ByteArray) : ByteArray :=
  ByteArray.mk #[0x78, 0x01] ++ storedBlocks rows ++ be32 (adler32 (cat rows))

/-- Cut `X` from byte `i` into pieces of at most 65535 bytes (fuel `f` = number of pieces). -/
def splitStored (X : ByteArray) : Nat → Nat → List ByteArray
  | 0, _ => []
  | f+1, i =>
    if i < X.size then X.extract i (min (i + 65535) X.size) :: splitStored X f (min (i + 65535) X.size)
    else []

/-- The stored-block payloads for `X`: `X.size / 65535 + 1` pieces of fuel suffice. -/
def storedPieces (X : ByteArray) : List ByteArray := splitStored X (X.size / 65535 + 1) 0

/-- Filtered scanlines: filter byte 0 then the row's RGBA bytes. -/
def rowList (pixels : ByteArray) (rb : Nat) : Nat → Nat → List ByteArray
  | 0, _ => []
  | k+1, y => (ByteArray.mk #[0] ++ pixels.extract (y * rb) (y * rb + rb)) :: rowList pixels rb k (y+1)

def tyIHDRb : ByteArray := ⟨#[73, 72, 68, 82]⟩
def tyIDATb : ByteArray := ⟨#[73, 68, 65, 84]⟩
def tyIENDb : ByteArray := ⟨#[73, 69, 78, 68]⟩

def ihdrData (w h : Nat) : ByteArray := be32 w ++ be32 h ++ ByteArray.mk #[8, 6, 0, 0, 0]

/-- The VP-L3 stored-block encoder (kept: it is the proven fallback of the dynamic encoder). -/
def encodeStored (img : Image) : ByteArray :=
  pngSig ++ chunk tyIHDRb (ihdrData img.width img.height) ++
    chunk tyIDATb (zlibStored (storedPieces (cat (rowList img.pixels (img.width * 4) img.height 0)))) ++
    chunk tyIENDb ByteArray.empty

/-! ## Dynamic encoder
  VP-L3 follow-up F1: a dynamic-Huffman DEFLATE encoder (RFC 1951 BTYPE 2) with LZ77 matching
  and code-length trees, in pure Lean (core only, no `partial`, no FFI).

  Output: one final dynamic block. HLIT = 286, HDIST = 30, HCLEN = 19 (all fixed at their
  maximum), the 316 literal/length + distance code lengths are sent as code-length symbols
  0..15 only (the run-length symbols 16/17/18 are not used; header measured 49-117 bytes on PngSuite),
  then the tokens, then end-of-block, then padding to a byte and Adler-32.

  How the round trip is proved (`Png/DynProof.lean`):
  * the bit writer, the field layout, the zlib framing and the decoder's walk over the stream
    are proved for every input;
  * the three Huffman tables are built with the decoder's own `buildTable`, and the encoder
    checks, per table, that every used symbol's reversed canonical code selects that symbol in
    the decoder's table (`tableOK`); the LZ77 tokens are checked to expand back to the input
    and to be encodable (`toksOK`, `expandToks`). These are finite checks run by the encoder
    on its own output; when one fails the encoder falls back to the proven stored encoder.
    The theorem therefore holds for every image; the checks are what the proof uses in place
    of a general canonical-Huffman / LZ77 correctness proof.
-/


/-! ## Tokens -/

inductive Tok where
  | lit (b : UInt8)
  | ref (len dist : Nat)

def tokLen : Tok → Nat
  | .lit _ => 1
  | .ref len _ => len

def expandTok (out : ByteArray) : Tok → ByteArray
  | .lit b => out.push b
  | .ref len dist => copyBack out dist len

/-! ## Bit writer (LSB-first): whole bytes in `out`, `n` pending bits in `acc` -/

structure BW where
  out : ByteArray
  acc : Nat
  n : Nat

def BW.flush : Nat → BW → BW
  | 0, w => w
  | k+1, w => if 8 ≤ w.n then BW.flush k ⟨w.out.push (w.acc % 256).toUInt8, w.acc / 256, w.n - 8⟩ else w

/-- Append the `k` low bits of `v` (`k ≤ 16`). -/
def BW.put (w : BW) (v k : Nat) : BW := BW.flush 3 ⟨w.out, w.acc + v * 2 ^ w.n, w.n + k⟩

def writeFields : List (Nat × Nat) → BW → BW
  | [], w => w
  | (v, k) :: fs, w => writeFields fs (w.put v k)

def BW.finish (w : BW) : ByteArray := if w.n = 0 then w.out else w.out.push (w.acc % 256).toUInt8

/-! ## LZ77 (hash chains, greedy, window 32768, lengths 3..258) -/

def hash3 (X : ByteArray) (i : Nat) : Nat :=
  ((byteAt X i).toNat * 1024 + (byteAt X (i+1)).toNat * 32 + (byteAt X (i+2)).toNat * 7919) % 32768

def matchLen (X : ByteArray) (i j : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f+1, k => if byteAt X (i+k) == byteAt X (j+k) then matchLen X i j f (k+1) else k

/-- Walk the hash chain from candidate `c` (stored as position+1, 0 = none). -/
def bestMatch (X : ByteArray) (prev : Array Nat) (i maxl : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, bl, bd => (bl, bd)
  | f+1, c, bl, bd =>
    if c = 0 then (bl, bd) else
    let j := c - 1
    if j ≥ i ∨ i - j > 32768 then (bl, bd) else
    let l := matchLen X i j maxl 0
    let bl' := if l > bl then l else bl
    let bd' := if l > bl then i - j else bd
    if bl' ≥ maxl then (bl', bd') else bestMatch X prev i maxl f (prev.getD (j % 32768) 0) bl' bd'

def lzInsert (X : ByteArray) (hp : Array Nat × Array Nat) (i : Nat) : Array Nat × Array Nat :=
  if i + 3 ≤ X.size then
    let h := hash3 X i
    let old := hp.1.getD h 0
    (hp.1.setIfInBounds h (i+1), hp.2.setIfInBounds (i % 32768) old)
  else hp

def lzInsertRange (X : ByteArray) : Nat → Nat → Array Nat × Array Nat → Array Nat × Array Nat
  | 0, _, hp => hp
  | k+1, i, hp => lzInsertRange X k (i+1) (lzInsert X hp i)

def lzGo (X : ByteArray) : Nat → Nat → Array Nat × Array Nat → Array Tok → Array Tok
  | 0, _, _, toks => toks
  | f+1, i, hp, toks =>
    if i ≥ X.size then toks else
    if i + 3 > X.size then lzGo X f (i+1) hp (toks.push (.lit (byteAt X i))) else
    let c := hp.1.getD (hash3 X i) 0
    let maxl := min 258 (X.size - i)
    let m := bestMatch X hp.2 i maxl 48 c 0 0
    if m.1 ≥ 3 then
      lzGo X f (i + m.1) (lzInsertRange X m.1 i hp) (toks.push (.ref m.1 m.2))
    else
      lzGo X f (i+1) (lzInsert X hp i) (toks.push (.lit (byteAt X i)))

def lz77 (X : ByteArray) : Array Tok :=
  lzGo X (X.size + 1) 0 (Array.replicate 32768 0, Array.replicate 32768 0) #[]

/-! ## Symbols for lengths and distances -/

/-- Largest `k < fuel` with `base[k] ≤ v` (0 if none). -/
def findSym (base : Array Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v => if base.getD k 0 ≤ v then k else findSym base k v

/-! ## Huffman code lengths (two-smallest merge, O(m²) for m ≤ 286, limited by halving) -/

/-- Index of the smallest alive weight other than `skip` (ties: lowest index); `none` if none. -/
def minAlive (w : Array Nat) (alive : Array Bool) (skip : Nat) : Nat → Nat → Option Nat → Option Nat
  | 0, _, best => best
  | k+1, i, best =>
    if alive.getD i false ∧ i ≠ skip then
      match best with
      | none => minAlive w alive skip k (i+1) (some i)
      | some b => minAlive w alive skip k (i+1) (if w.getD i 0 < w.getD b 0 then some i else some b)
    else minAlive w alive skip k (i+1) best

def mergeLoop : Nat → Array Nat → Array Bool → Array Nat → Array Nat × Array Bool × Array Nat
  | 0, w, alive, par => (w, alive, par)
  | k+1, w, alive, par =>
    match minAlive w alive w.size w.size 0 none with
    | none => (w, alive, par)
    | some a =>
      match minAlive w alive a w.size 0 none with
      | none => (w, alive, par)
      | some b =>
        let idx := w.size
        mergeLoop k (w.push (w.getD a 0 + w.getD b 0))
          (((alive.setIfInBounds a false).setIfInBounds b false).push true)
          (((par.setIfInBounds a (idx+1)).setIfInBounds b (idx+1)).push 0)

def depthOf (par : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, d => d
  | k+1, i, d => let p := par.getD i 0; if p = 0 then d else depthOf par k (p - 1) (d+1)

def huffOnce (freq : Array Nat) : Array Nat :=
  let n := freq.size
  let m := (freq.toList.filter (· > 0)).length
  if m = 0 then Array.replicate n 0
  else if m = 1 then freq.map (fun f => if f > 0 then 1 else 0)
  else
    let r := mergeLoop (m - 1) freq (freq.map (· > 0)) (Array.replicate n 0)
    (Array.range n).map (fun s => if freq.getD s 0 = 0 then 0 else depthOf r.2.2 (2 * n + 2) s 0)

def huffLens (freq : Array Nat) (maxLen : Nat) : Nat → Array Nat
  | 0 => huffOnce freq
  | k+1 =>
    let l := huffOnce freq
    if l.all (· ≤ maxLen) then l
    else huffLens (freq.map (fun f => if f = 0 then 0 else max 1 (f / 2))) maxLen k

/-- At least two used symbols (a complete code; zlib does the same). -/
def atLeastTwo (freq : Array Nat) : Array Nat :=
  let m := (freq.toList.filter (· > 0)).length
  if m ≥ 2 then freq
  else if m = 1 then
    if freq.getD 0 0 = 0 then freq.setIfInBounds 0 1 else freq.setIfInBounds 1 1
  else (freq.setIfInBounds 0 1).setIfInBounds 1 1

/-- Reversed canonical codes, computed exactly as the decoder's `buildTable` assigns them. -/
def canonGo (lens : Array Nat) : Nat → Nat → Array Nat → Array Nat → Array Nat
  | 0, _, _, acc => acc
  | k+1, s, next, acc =>
    let l := lens.getD s 0
    if l = 0 then canonGo lens k (s+1) next (acc.push 0)
    else canonGo lens k (s+1) (next.modify l (· + 1)) (acc.push (revBits (next.getD l 0) l 0))

def canon (lens : Array Nat) : Array Nat :=
  let count := (countLens lens lens.size 0 (Array.replicate 16 0)).setIfInBounds 0 0
  canonGo lens lens.size 0 (nextCodes count 15 1 0 #[0]) #[]

/-! ## Encoder-side checks (finite, run on the encoder's own tables) -/

/-- Symbol `s` has length `l > 0`, reversed code `r < 2^l`, and every table index whose low `l`
    bits are `r` holds the entry `(s, l)`: the decoder reading `r` returns `s`. -/
def symOK (t : HTable) (lens rc : Array Nat) (s : Nat) : Bool :=
  let l := lens.getD s 0
  let r := rc.getD s 0
  decide (0 < l) && decide (l ≤ t.bits) && decide (t.bits ≤ 15) && decide (r < 2 ^ l) &&
    (List.range (2 ^ (t.bits - l))).all (fun j =>
      decide ((t.tab.getD (r + 2 ^ l * j) 0 >>> 4).toNat = s) &&
      decide ((t.tab.getD (r + 2 ^ l * j) 0 &&& 15).toNat = l))

def tableOK (t : HTable) (lens rc : Array Nat) (n : Nat) : Bool :=
  (List.range n).all (fun s => decide (lens.getD s 0 = 0) || symOK t lens rc s)

/-- A token is encodable at output size `n`. -/
def tokOK (L1 L2 : Array Nat) (n : Nat) : Tok → Bool
  | .lit b => decide (L1.getD b.toNat 0 ≠ 0)
  | .ref len dist =>
    let i := findSym lenBase 29 len
    let d := findSym distBase 30 dist
    decide (i < 29) && decide (lenBase.getD i 0 ≤ len) && decide (len - lenBase.getD i 0 < 2 ^ lenExtra.getD i 0) &&
    decide (d < 30) && decide (distBase.getD d 0 ≤ dist) && decide (dist - distBase.getD d 0 < 2 ^ distExtra.getD d 0) &&
    decide (dist ≤ n) && decide (L1.getD (257 + i) 0 ≠ 0) && decide (L2.getD d 0 ≠ 0)

def toksOK (L1 L2 : Array Nat) : Nat → List Tok → Bool
  | _, [] => true
  | n, t :: ts => tokOK L1 L2 n t && toksOK L1 L2 (n + tokLen t) ts

/-! ## Field layout -/

structure Codes where
  L1 : Array Nat
  R1 : Array Nat
  L2 : Array Nat
  R2 : Array Nat

def tokFields (c : Codes) : Tok → List (Nat × Nat)
  | .lit b => [(c.R1.getD b.toNat 0, c.L1.getD b.toNat 0)]
  | .ref len dist =>
    let i := findSym lenBase 29 len
    let d := findSym distBase 30 dist
    [(c.R1.getD (257 + i) 0, c.L1.getD (257 + i) 0), (len - lenBase.getD i 0, lenExtra.getD i 0),
     (c.R2.getD d 0, c.L2.getD d 0), (dist - distBase.getD d 0, distExtra.getD d 0)]

def hdrFields : List (Nat × Nat) := [(1, 1), (2, 2), (29, 5), (29, 5), (15, 4)]

def clFields (vals : List Nat) : List (Nat × Nat) := vals.map (fun v => (v, 3))

def lenFields (cl R0 : Array Nat) (lens : List Nat) : List (Nat × Nat) :=
  lens.map (fun v => (R0.getD v 0, cl.getD v 0))

def eobFields (c : Codes) : List (Nat × Nat) := [(c.R1.getD 256 0, c.L1.getD 256 0)]

/-- The decoder's `readCLens` fold, replayed (so both sides build the same code-length table). -/
def clSet (a : Array Nat) : Nat → List Nat → Array Nat
  | _, [] => a
  | i, v :: vs => clSet (a.setIfInBounds (clOrder.getD i 0) v) (i+1) vs

/-! ## The dynamic zlib stream -/

def bwEmpty : BW := ⟨ByteArray.empty, 0, 0⟩

/-- Everything the encoder computes before writing bits. -/
structure Plan where
  toks : Array Tok
  vals : Array Nat
  lens : Array Nat
  cl : Array Nat

def mkPlan (X : ByteArray) : Plan :=
  let toks := lz77 X
  let lf0 := (Array.replicate 286 0).modify 256 (· + 1)
  let freqs := toks.foldl (fun (fr : Array Nat × Array Nat) t =>
    match t with
    | .lit b => (fr.1.modify b.toNat (· + 1), fr.2)
    | .ref len dist => (fr.1.modify (257 + findSym lenBase 29 len) (· + 1),
                        fr.2.modify (findSym distBase 30 dist) (· + 1))) (lf0, Array.replicate 30 0)
  let llens := huffLens freqs.1 15 24
  let dlens := huffLens (atLeastTwo freqs.2) 15 24
  let lens := llens ++ dlens
  let clf := atLeastTwo (lens.foldl (fun c v => c.modify v (· + 1)) (Array.replicate 19 0))
  let cllens := huffLens clf 7 24
  let vals := clOrder.map (fun s => cllens.getD s 0)
  ⟨toks, vals, lens, clSet (Array.replicate 19 0) 0 vals.toList⟩

def dynCheck (X : ByteArray) (p : Plan) (clt lt dt : HTable) : Bool :=
  let L1 := p.lens.extract 0 286
  let L2 := p.lens.extract 286 316
  decide (p.lens.size = 316) && decide (p.vals.size = 19) &&
  p.vals.toList.all (fun v => decide (v < 8)) &&
  p.lens.toList.all (fun v => decide (v < 16) && decide (p.cl.getD v 0 ≠ 0)) &&
  decide (L1.getD 256 0 ≠ 0) &&
  tableOK clt p.cl (canon p.cl) 19 && tableOK lt L1 (canon L1) 286 && tableOK dt L2 (canon L2) 30 &&
  toksOK L1 L2 0 p.toks.toList &&
  (p.toks.foldl expandTok ByteArray.empty == X)

def dynBody (p : Plan) : ByteArray :=
  let L1 := p.lens.extract 0 286
  let L2 := p.lens.extract 286 316
  let c : Codes := ⟨L1, canon L1, L2, canon L2⟩
  let w := writeFields hdrFields bwEmpty
  let w := writeFields (clFields p.vals.toList) w
  let w := writeFields (lenFields p.cl (canon p.cl) p.lens.toList) w
  let w := p.toks.foldl (fun w t => writeFields (tokFields c t) w) w
  (writeFields (eobFields c) w).finish

/-- The dynamic zlib stream, or `none` when a check fails (then the stored encoder is used). -/
def dynZlib (X : ByteArray) : Option ByteArray :=
  let p := mkPlan X
  match buildTable p.cl false, buildTable (p.lens.extract 0 286) true,
        buildTable (p.lens.extract 286 316) true with
  | .ok clt, .ok lt, .ok dt =>
    if dynCheck X p clt lt dt then
      let D := ByteArray.mk #[0x78, 0x01] ++ dynBody p ++ be32 (adler32 X)
      if D.size < 1073741824 then some D else none
    else none
  | _, _, _ => none


/-- zlib stream for the filtered scanlines: dynamic Huffman when its checks pass, else stored. -/
def zlibAuto (X : ByteArray) : ByteArray :=
  match dynZlib X with
  | some D => D
  | none => zlibStored (storedPieces X)

/-- **The encoder** (VP-L3 F1): RGBA8, filter 0, dynamic-Huffman DEFLATE. -/
def encode (img : Image) : ByteArray :=
  pngSig ++ chunk tyIHDRb (ihdrData img.width img.height) ++
    chunk tyIDATb (zlibAuto (cat (rowList img.pixels (img.width * 4) img.height 0))) ++
    chunk tyIENDb ByteArray.empty

end Png
