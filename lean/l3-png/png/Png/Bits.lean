import Png.Decode
/-! # The decoder's bit reader, specified (VP-L3 F1 proof, part 1)

  `bitOf src k` is bit `k` of the byte string, LSB-first inside each byte (DEFLATE order),
  defined through `byteAt` (0 past the end). `bitsVal src q n` is the number whose binary digits
  are the `n` bits starting at bit `q`. The reader invariant `Inv src s q` says: the buffer holds
  exactly the `s.cnt` bits starting at bit `q`, and `s.pos` is the next byte after them.
  Every lemma below is about the decoder's own functions in `Png/Decode.lean`. -/

namespace Png

def bitOf (src : ByteArray) (k : Nat) : Nat := (byteAt src (k / 8)).toNat / 2 ^ (k % 8) % 2

def bitsVal (src : ByteArray) (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bitsVal src q n + 2 ^ n * bitOf src (q + n)

theorem bitOf_le (src : ByteArray) (k : Nat) : bitOf src k ≤ 1 := by
  have := Nat.mod_lt ((byteAt src (k / 8)).toNat / 2 ^ (k % 8)) (show 2 > 0 by decide)
  unfold bitOf; omega

theorem bitsVal_lt (src : ByteArray) (q : Nat) : ∀ n, bitsVal src q n < 2 ^ n
  | 0 => by simp [bitsVal]
  | n+1 => by
    have ih := bitsVal_lt src q n
    have hb : 2 ^ n * bitOf src (q + n) ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ (bitOf_le src _)
    simp only [bitsVal, Nat.pow_succ]
    omega

theorem bitsVal_add (src : ByteArray) (q a : Nat) : ∀ b,
    bitsVal src q (a + b) = bitsVal src q a + 2 ^ a * bitsVal src (q + a) b
  | 0 => by simp [bitsVal]
  | b+1 => by
    rw [← Nat.add_assoc, bitsVal, bitsVal_add src q a b, bitsVal, Nat.pow_add, Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc, Nat.add_assoc q a b]

theorem bitsVal_mod (src : ByteArray) (q m n : Nat) (h : m ≤ n) :
    bitsVal src q n % 2 ^ m = bitsVal src q m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitsVal_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitsVal_lt _ _ _)]

theorem bitsVal_div (src : ByteArray) (q m n : Nat) (h : m ≤ n) :
    bitsVal src q n / 2 ^ m = bitsVal src (q + m) (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitsVal_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
    Nat.div_eq_of_lt (bitsVal_lt _ _ _), Nat.zero_add, Nat.add_sub_cancel_left]

/-- Bits that agree with the binary digits of `T` give `T mod 2^n`. -/
theorem bitsVal_of_bits (src : ByteArray) (q T : Nat) : ∀ n,
    (∀ k, k < n → bitOf src (q + k) = T / 2 ^ k % 2) → bitsVal src q n = T % 2 ^ n
  | 0, _ => by simp [bitsVal, Nat.mod_one]
  | n+1, h => by
    rw [bitsVal, bitsVal_of_bits src q T n (fun k hk => h k (by omega)), h n (by omega),
      Nat.mod_pow_succ]

theorem bitsVal_byte (src : ByteArray) (p : Nat) :
    bitsVal src (8 * p) 8 = (byteAt src p).toNat := by
  rw [bitsVal_of_bits src (8 * p) (byteAt src p).toNat 8]
  · exact Nat.mod_eq_of_lt (by have := (byteAt src p).toNat_lt; simpa using this)
  · intro k hk
    unfold bitOf
    rw [show (8 * p + k) / 8 = p by omega, show (8 * p + k) % 8 = k by omega]

/-! ## UInt32 facts used by the reader -/

theorem toNat_toUInt32_small (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem mask_toNat (n : Nat) (h : n < 32) :
    ((1 : UInt32) <<< n.toUInt32 - 1).toNat = 2 ^ n - 1 := by
  have h1 : ((1 : UInt32) <<< n.toUInt32).toNat = 2 ^ n := by
    rw [UInt32.toNat_shiftLeft, toNat_toUInt32_small n (by omega), Nat.mod_eq_of_lt h]
    simp only [UInt32.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)
  have hle : (1 : UInt32) ≤ (1 : UInt32) <<< n.toUInt32 := by
    rw [UInt32.le_iff_toNat_le, h1, UInt32.toNat_one]; exact Nat.one_le_two_pow
  rw [UInt32.toNat_sub_of_le _ _ hle, h1, UInt32.toNat_one]

theorem and_mask (x : UInt32) (n : Nat) (h : n < 32) :
    (x &&& ((1 : UInt32) <<< n.toUInt32 - 1)).toNat = x.toNat % 2 ^ n := by
  rw [UInt32.toNat_and, mask_toNat n h, Nat.and_two_pow_sub_one_eq_mod]

theorem shr_toNat (x : UInt32) (n : Nat) (h : n < 32) :
    (x >>> n.toUInt32).toNat = x.toNat / 2 ^ n := by
  rw [UInt32.toNat_shiftRight, toNat_toUInt32_small n (by omega), Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow]

theorem load_toNat (buf : UInt32) (b : UInt8) (cnt : Nat) (hc : cnt + 8 ≤ 32)
    (hb : buf.toNat < 2 ^ cnt) :
    (buf ||| (b.toUInt32 <<< cnt.toUInt32)).toNat = buf.toNat + 2 ^ cnt * b.toNat := by
  have hb8 : b.toNat < 2 ^ 8 := by have := b.toNat_lt; simpa using this
  have hs : (b.toUInt32 <<< cnt.toUInt32).toNat = 2 ^ cnt * b.toNat := by
    rw [UInt32.toNat_shiftLeft, toNat_toUInt32_small cnt (by omega),
      Nat.mod_eq_of_lt (show cnt < 32 by omega), UInt8.toNat_toUInt32, Nat.shiftLeft_eq, Nat.mul_comm]
    apply Nat.mod_eq_of_lt
    calc 2 ^ cnt * b.toNat < 2 ^ cnt * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left hb8 (Nat.two_pow_pos _)
      _ = 2 ^ (cnt + 8) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hc
  rw [UInt32.toNat_or, hs, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hb, Nat.add_comm]

/-! ## The reader invariant -/

def Inv (src : ByteArray) (s : BitState) (q : Nat) : Prop :=
  8 * s.pos = q + s.cnt ∧ s.buf.toNat = bitsVal src q s.cnt

theorem Inv.load {src : ByteArray} {s : BitState} {q : Nat} (h : Inv src s q) (hc : s.cnt + 8 ≤ 32) :
    Inv src ⟨s.pos + 1, s.buf ||| ((byteAt src s.pos).toUInt32 <<< s.cnt.toUInt32), s.cnt + 8⟩ q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp only; omega, ?_⟩
  simp only
  rw [load_toNat _ _ _ hc (by rw [h2]; exact bitsVal_lt _ _ _), h2, bitsVal_add,
    show q + s.cnt = 8 * s.pos by omega, bitsVal_byte]

theorem fillGo_spec (src : ByteArray) (n : Nat) (hn : n ≤ 16) : ∀ (k : Nat) (s : BitState) (q : Nat),
    Inv src s q → n ≤ s.cnt + 8 * k → q + n ≤ 8 * src.size →
    ∃ s', fillGo src n k s = .ok s' ∧ Inv src s' q ∧ n ≤ s'.cnt
  | 0, s, q, h, hk, _ => ⟨s, by simp [fillGo]; omega, h, by omega⟩
  | k+1, s, q, h, hk, hq => by
    unfold fillGo
    by_cases hc : s.cnt ≥ n
    · exact ⟨s, by simp [hc], h, hc⟩
    · rw [if_neg hc, if_pos (by have := h.1; omega)]
      exact fillGo_spec src n hn k _ q (h.load (by omega)) (by simp only; omega) hq

theorem getBits_spec (src : ByteArray) (s : BitState) (q n : Nat) (h : Inv src s q)
    (hn : n ≤ 16) (hq : q + n ≤ 8 * src.size) :
    ∃ s', getBits src s n = .ok (bitsVal src q n, s') ∧ Inv src s' (q + n) := by
  obtain ⟨s1, hf, h1, hn1⟩ := fillGo_spec src n hn 4 s q h (by omega) hq
  refine ⟨⟨s1.pos, s1.buf >>> n.toUInt32, s1.cnt - n⟩, ?_, ?_⟩
  · simp only [getBits, hf]
    rw [and_mask _ _ (by omega), h1.2, bitsVal_mod _ _ _ _ hn1]
  · refine ⟨by simp only; have := h1.1; omega, ?_⟩
    simp only
    rw [shr_toNat _ _ (by omega), h1.2, bitsVal_div _ _ _ _ hn1]

theorem fillAvail_spec (src : ByteArray) (n : Nat) (hn : n ≤ 16) : ∀ (k : Nat) (s : BitState) (q : Nat),
    Inv src s q → n ≤ s.cnt + 8 * k → q + n ≤ 8 * src.size →
    Inv src (fillAvail src n k s) q ∧ n ≤ (fillAvail src n k s).cnt
  | 0, s, q, h, hk, _ => by simp [fillAvail]; exact ⟨h, by omega⟩
  | k+1, s, q, h, hk, hq => by
    unfold fillAvail
    by_cases hc : s.cnt < n
    · rw [if_pos ⟨hc, by have := h.1; omega⟩]
      exact fillAvail_spec src n hn k _ q (h.load (by omega)) (by simp only; omega) hq
    · rw [if_neg (by omega)]; exact ⟨h, by omega⟩

end Png
