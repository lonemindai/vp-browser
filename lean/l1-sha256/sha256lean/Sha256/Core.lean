import Sha256.Padding
/-!
# SHA-256 (FIPS 180-4) in pure Lean 4: compression function and streaming hash

No FFI, no extern attributes, no implemented-by overrides: every function here is ordinary Lean, compiled by
the Lean compiler. Correctness is TESTED (NIST vectors, coreutils), not proven; only the padding
is proven (`Sha256.Padding`).
-/
namespace Sha256

def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- FIPS 180-4 §5.3.3 initial hash value. -/
def H0 : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
@[inline] def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
@[inline] def bsig0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
@[inline] def bsig1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
@[inline] def ssig0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
@[inline] def ssig1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- Big-endian 32-bit word at byte offset `i`. -/
@[inline] def getBE32 (bs : ByteArray) (i : Nat) : UInt32 :=
  ((bs.get! i).toUInt32 <<< 24) ||| ((bs.get! (i+1)).toUInt32 <<< 16) |||
  ((bs.get! (i+2)).toUInt32 <<< 8) ||| (bs.get! (i+3)).toUInt32

/-- Message schedule W₀..W₆₃ for the block at byte offset `off` (§6.2.2 step 1). -/
def schedule (bs : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for t in [0:16] do
    w := w.push (getBE32 bs (off + 4 * t))
  for t in [16:64] do
    w := w.push (ssig1 w[t-2]! + w[t-7]! + ssig0 w[t-15]! + w[t-16]!)
  return w

/-- The 64 rounds (§6.2.2 steps 2-3). -/
def rounds (w : Array UInt32) (i : Nat) (a b c d e f g h : UInt32) : State :=
  if i < 64 then
    let t1 := h + bsig1 e + ch e f g + K[i]! + w[i]!
    let t2 := bsig0 a + maj a b c
    rounds w (i + 1) (t1 + t2) a b c (d + t1) e f g
  else ⟨a, b, c, d, e, f, g, h⟩
termination_by 64 - i

/-- Compression of one 64-byte block at offset `off` (§6.2.2 step 4). -/
def compress (s : State) (bs : ByteArray) (off : Nat) : State :=
  let r := rounds (schedule bs off) 0 s.a s.b s.c s.d s.e s.f s.g s.h
  ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

/-- Compress blocks `i, i+1, …, n-1` of `bs`. -/
def compressBlocks (s : State) (bs : ByteArray) (i n : Nat) : State :=
  if i < n then compressBlocks (compress s bs (64 * i)) bs (i + 1) n else s
termination_by n - i

/-- Hash a whole in-memory message. -/
def hashBytes (m : ByteArray) : State :=
  let nfull := m.size / 64
  let s := compressBlocks H0 m 0 nfull
  let fin := finalBlocks (m.extract (64 * nfull) m.size) m.size
  compressBlocks s fin 0 (fin.size / 64)

/-- Read size for streaming. -/
def chunkSize : USize := 1048576

/-- Streaming hash of a handle: whole 64-byte blocks are compressed as they arrive, the tail
(< 64 bytes) is carried, and at end of input `finalBlocks` (proven: a whole number of blocks)
is compressed. -/
partial def hashStream (readChunk : USize → IO ByteArray) : IO State := do
  let rec loop (s : State) (carry : ByteArray) (total : Nat) : IO State := do
    let chunk ← readChunk chunkSize
    if chunk.isEmpty then
      let fin := finalBlocks carry total
      return compressBlocks s fin 0 (fin.size / 64)
    else
      let data := if carry.isEmpty then chunk else carry ++ chunk
      let nfull := data.size / 64
      let s' := compressBlocks s data 0 nfull
      loop s' (data.extract (64 * nfull) data.size) (total + chunk.size)
  loop H0 ByteArray.empty 0

def hexDigit (n : UInt32) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def hexWord (x : UInt32) : String := Id.run do
  let mut out := ""
  for k in [0:8] do
    out := out.push (hexDigit ((x >>> (28 - 4 * k).toUInt32) &&& 0xf))
  return out

def State.hex (s : State) : String :=
  hexWord s.a ++ hexWord s.b ++ hexWord s.c ++ hexWord s.d ++
  hexWord s.e ++ hexWord s.f ++ hexWord s.g ++ hexWord s.h

end Sha256
