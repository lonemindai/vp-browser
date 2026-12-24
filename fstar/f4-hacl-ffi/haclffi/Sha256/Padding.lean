/-!
# SHA-256 message padding (FIPS 180-4 §5.1.1) and the padding theorem

A message of `n` bytes is followed by the byte `0x80`, then `zeroCount n` zero bytes, then the
message length in BITS as a 64-bit big-endian integer. The padding theorem: the padded length is
a multiple of 64 bytes (512 bits). Core Lean only (no Mathlib); proofs close with `simp`/`omega`.
The executable (`Sha256.Core`) calls `finalBlocks` below, i.e. exactly the function proven here.
-/
namespace Sha256

/-- Number of zero bytes after `0x80` for a message of `n` bytes: the least `z ≥ 0` with
`n + 1 + z + 8 ≡ 0 (mod 64)`. -/
def zeroCount (n : Nat) : Nat := (119 - n % 64) % 64

/-- `x` as 8 big-endian bytes, taken mod 2^64 (FIPS 180-4 has a 64-bit length field and allows only messages under 2^64 bits; longer input is outside the standard). -/
def be64 (x : Nat) : List UInt8 :=
  [56, 48, 40, 32, 24, 16, 8, 0].map fun s => UInt8.ofNat (x >>> s)

/-- The bytes appended to a message whose last partial block holds `n` bytes and whose total
length is `total` bytes. -/
def padding (n total : Nat) : List UInt8 :=
  0x80 :: (List.replicate (zeroCount n) 0 ++ be64 (8 * total))

/-- The padded message (spec level, on lists). -/
def pad (m : List UInt8) : List UInt8 := m ++ padding m.length m.length

theorem be64_length (x : Nat) : (be64 x).length = 8 := by simp [be64]

theorem padding_length (n t : Nat) : (padding n t).length = zeroCount n + 9 := by
  simp [padding, be64_length]

theorem zeroCount_lt (n : Nat) : zeroCount n < 64 := by unfold zeroCount; omega

/-- Core padding fact: `n` bytes followed by their padding fill whole 64-byte blocks. -/
theorem padding_aligned (n t : Nat) : (n + (padding n t).length) % 64 = 0 := by
  rw [padding_length]; unfold zeroCount; omega

/-- **Padding theorem.** The padded message length is a multiple of 64 bytes. -/
theorem pad_length_mod64 (m : List UInt8) : (pad m).length % 64 = 0 := by
  have := padding_aligned m.length m.length
  simp only [pad, List.length_append]; exact this

/-- The padding adds between 9 and 72 bytes. -/
theorem pad_length_bounds (m : List UInt8) :
    m.length + 9 ≤ (pad m).length ∧ (pad m).length ≤ m.length + 72 := by
  simp only [pad, List.length_append, padding_length]
  have := zeroCount_lt m.length; omega

/-- The padding is minimal: the padded length is the least multiple of 64 that is at least
`length + 9` (room for `0x80` and the 8-byte length field). -/
theorem pad_length_minimal (m : List UInt8) (L : Nat) (h1 : m.length + 9 ≤ L) (h2 : L % 64 = 0) :
    (pad m).length ≤ L := by
  simp only [pad, List.length_append, padding_length]
  unfold zeroCount; omega

/-- The message is a prefix of its padding. -/
theorem pad_prefix (m : List UInt8) : m <+: pad m := List.prefix_append _ _

/-- The padded message ends with the bit length, big-endian. -/
theorem pad_suffix (m : List UInt8) : be64 (8 * m.length) <:+ pad m := by
  simp only [pad, padding]
  exact ⟨m ++ 0x80 :: List.replicate (zeroCount m.length) 0, by simp⟩

/-- The padding depends on the partial-block length only mod 64. -/
theorem padding_mod (n t : Nat) : padding (n % 64) t = padding n t := by
  simp [padding, zeroCount]

/-- Streaming link: hashing whole blocks first and padding the tail afterwards produces the
same padded message as `pad`, for any number `k` of whole blocks taken off the front. -/
theorem pad_split (m : List UInt8) (k : Nat) (hk : 64 * k ≤ m.length) :
    pad m = m.take (64 * k) ++ (m.drop (64 * k) ++ padding (m.drop (64 * k)).length m.length) := by
  have hlen : (m.drop (64 * k)).length % 64 = m.length % 64 := by
    simp [List.length_drop]; omega
  rw [← padding_mod, hlen, padding_mod, ← List.append_assoc, List.take_append_drop]
  rfl

/-- The runtime finaliser: the unprocessed tail followed by its padding, as a `ByteArray`.
`Sha256.Core.hashStream` calls exactly this. -/
def finalBlocks (tail : ByteArray) (total : Nat) : ByteArray :=
  tail ++ ⟨(padding tail.size total).toArray⟩

/-- **Padding theorem, runtime form.** The final buffer the executable hashes is a whole number
of 64-byte blocks, for every tail and total length. -/
theorem finalBlocks_size_mod64 (tail : ByteArray) (total : Nat) :
    (finalBlocks tail total).size % 64 = 0 := by
  have h := padding_aligned tail.size total
  simp only [finalBlocks, ByteArray.size_append]
  have e : ({ data := (padding tail.size total).toArray } : ByteArray).size
      = (padding tail.size total).length := by
    show (padding tail.size total).toArray.size = _; simp only [List.size_toArray]
  rw [e]; exact h

end Sha256
