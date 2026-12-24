/-
  VP-F3 bar 4: the Lean CRC-32 used for the cross-check is VP-L3's, copied VERBATIM from
  tickets/20261206-producer-vp-l3/png/Png/Decode.lean (sha256 4c624baca0a34486751e744ec35fbe6b61e26cfb28110700902ac0dda22e613d),
  line 51 (byteAt) and lines 58-76 (CRC-32 section: crcByte, mkCrcTable, crcTable, crcGo, crc32).
  run_all.sh re-cuts those lines from the source and compares them with this file byte for byte.
  Core Lean 4.36.0 only, no Mathlib, no FFI.
-/
namespace Png

@[inline] def byteAt (bs : ByteArray) (i : Nat) : UInt8 := (bs[i]?).getD 0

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

end Png
