import Png.Bits
import Png.Lemmas
/-! # Fields: what the encoder writes and what the decoder reads (VP-L3 F1 proof, part 2)

  A field `(v, w)` is the number `v < 2^w` written in `w` bits, LSB first. A list of fields is
  the number `sval fs` in `slen fs` bits. `Rd src E q fs` says the bits of `src` from bit `q`
  are exactly the fields `fs`, ending at bit `E`, with 32 more bits of input after `E`.
  `WR w S L` is the writer invariant: the bit writer `w` has written the number `S` in `L` bits. -/

namespace Png

def sval : List (Nat × Nat) → Nat
  | [] => 0
  | (v, w) :: fs => v + 2 ^ w * sval fs

def slen : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: fs => w + slen fs

def FieldsOK (fs : List (Nat × Nat)) : Prop := ∀ f ∈ fs, f.1 < 2 ^ f.2 ∧ f.2 ≤ 16

theorem slen_append : ∀ (A B : List (Nat × Nat)), slen (A ++ B) = slen A + slen B
  | [], B => by simp [slen]
  | (v, w) :: A, B => by simp only [List.cons_append, slen, slen_append A B]; omega

theorem sval_append : ∀ (A B : List (Nat × Nat)), sval (A ++ B) = sval A + 2 ^ slen A * sval B
  | [], B => by simp [sval, slen]
  | (v, w) :: A, B => by
    simp only [List.cons_append, sval, slen, sval_append A B, Nat.pow_add, Nat.mul_add, Nat.mul_assoc,
      Nat.add_assoc]

theorem sval_lt : ∀ fs : List (Nat × Nat), FieldsOK fs → sval fs < 2 ^ slen fs
  | [], _ => by simp [sval, slen]
  | (v, w) :: fs, h => by
    have h1 := (h (v, w) (by simp)).1
    have ih := sval_lt fs (fun f hf => h f (by simp [hf]))
    simp only [sval, slen, Nat.pow_add]
    have : 2 ^ w * sval fs + 2 ^ w ≤ 2 ^ w * 2 ^ slen fs := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    simp only at h1; omega

def Rd (src : ByteArray) (E q : Nat) (fs : List (Nat × Nat)) : Prop :=
  bitsVal src q (slen fs) = sval fs ∧ FieldsOK fs ∧ q + slen fs = E ∧ E + 32 ≤ 8 * src.size

theorem Rd.peel {src : ByteArray} {E q v w : Nat} {fs : List (Nat × Nat)} (h : Rd src E q ((v, w) :: fs)) :
    bitsVal src q w = v ∧ Rd src E (q + w) fs ∧ v < 2 ^ w ∧ w ≤ 16 ∧ q + w + 16 ≤ 8 * src.size := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hv := h2 (v, w) (by simp)
  simp only at hv
  simp only [slen, sval] at h1 h3
  rw [bitsVal_add] at h1
  have hm := congrArg (· % 2 ^ w) h1
  have hd := congrArg (· / 2 ^ w) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitsVal_lt _ _ _), Nat.mod_eq_of_lt hv.1] at hm
  simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (bitsVal_lt _ _ _),
    Nat.div_eq_of_lt hv.1, Nat.zero_add] at hd
  exact ⟨hm, ⟨hd, fun f hf => h2 f (by simp [hf]), by omega, h4⟩, hv.1, hv.2, by omega⟩

theorem Rd.le {src : ByteArray} {E q : Nat} {fs : List (Nat × Nat)} (h : Rd src E q fs) :
    q + 32 ≤ 8 * src.size := by
  have := h.2.2.1; have := h.2.2.2; omega

/-! ## The writer -/

def WR (w : BW) (S L : Nat) : Prop :=
  w.out.size * 8 + w.n = L ∧ S < 2 ^ L ∧ w.acc = S / 2 ^ (8 * w.out.size) ∧
  ∀ k, k < 8 * w.out.size → bitOf w.out k = S / 2 ^ k % 2

theorem byteAt_push_lt (a : ByteArray) (b : UInt8) (i : Nat) (h : i < a.size) :
    byteAt (a.push b) i = byteAt a i := by
  rw [byteAt_of_lt (by simp [ByteArray.size_push]; omega), byteAt_of_lt h]
  have h' : i < a.data.size := h
  show (a.data.push b)[i]'(by simp; omega) = a.data[i]
  exact Array.getElem_push_lt h'

theorem byteAt_push_eq (a : ByteArray) (b : UInt8) : byteAt (a.push b) a.size = b := by
  rw [byteAt_of_lt (by simp [ByteArray.size_push])]
  show (a.data.push b)[a.data.size]'(by simp) = b
  exact Array.getElem_push_eq

theorem bitOf_push_lt (a : ByteArray) (b : UInt8) (k : Nat) (h : k < 8 * a.size) :
    bitOf (a.push b) k = bitOf a k := by
  unfold bitOf; rw [byteAt_push_lt _ _ _ (by omega)]

/-- Bit `j < 8` of `acc % 256` is bit `j` of `acc`. -/
theorem mod256_bit (acc j : Nat) (hj : j < 8) : acc % 256 / 2 ^ j % 2 = acc / 2 ^ j % 2 := by
  have h1 : (256 : Nat) = 2 ^ j * 2 ^ (8 - j) := by rw [← Nat.pow_add, show j + (8 - j) = 8 by omega]
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact ⟨2 ^ (8 - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩

theorem bitOf_push_new (a : ByteArray) (acc S : Nat) (k : Nat) (hk1 : 8 * a.size ≤ k) (hk2 : k < 8 * a.size + 8)
    (hacc : acc = S / 2 ^ (8 * a.size)) :
    bitOf (a.push (acc % 256).toUInt8) k = S / 2 ^ k % 2 := by
  unfold bitOf
  rw [show k / 8 = a.size by omega, byteAt_push_eq]
  have hlt : acc % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [show ((acc % 256).toUInt8).toNat = acc % 256 by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]]
  rw [mod256_bit _ _ (by omega), hacc, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3; omega

theorem flush_spec : ∀ (f : Nat) (w : BW) (S L : Nat), WR w S L → w.n < 8 * (f + 1) →
    WR (BW.flush f w) S L ∧ (BW.flush f w).n < 8
  | 0, w, S, L, h, hn => by simp [BW.flush]; exact ⟨h, by omega⟩
  | f+1, ⟨out, acc, n⟩, S, L, h, hn => by
    unfold BW.flush
    simp only at hn ⊢
    by_cases h8 : 8 ≤ n
    · rw [if_pos h8]
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply flush_spec f _ S L _ (by simp only; omega)
      simp only at h1 h2 h3 h4
      refine ⟨by simp only [ByteArray.size_push]; omega, h2, ?_, ?_⟩
      · simp only [ByteArray.size_push]
        rw [h3, Nat.div_div_eq_div_mul, show 8 * (out.size + 1) = 8 * out.size + 8 by omega, Nat.pow_add]
      · intro k hk
        simp only [ByteArray.size_push] at hk
        by_cases hk' : k < 8 * out.size
        · rw [bitOf_push_lt _ _ _ hk', h4 k hk']
        · exact bitOf_push_new _ _ _ _ (by omega) (by omega) h3
    · rw [if_neg h8]; exact ⟨h, by simp only; omega⟩

theorem add_pow_bit (S L v k : Nat) (hk : k < L) : (S + 2 ^ L * v) / 2 ^ k % 2 = S / 2 ^ k % 2 := by
  have : 2 ^ L * v = 2 ^ k * (2 * (2 ^ (L - k - 1) * v)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 2; omega
  rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]

theorem put_spec (w : BW) (S L v k : Nat) (h : WR w S L) (hn : w.n < 8) (hv : v < 2 ^ k) (hk : k ≤ 16) :
    WR (w.put v k) (S + 2 ^ L * v) (L + k) ∧ (w.put v k).n < 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply flush_spec 3 _ _ _ _ (by simp only; omega)
  refine ⟨by simp only; omega, ?_, ?_, ?_⟩
  · rw [Nat.pow_add]
    have : 2 ^ L * v + 2 ^ L ≤ 2 ^ L * 2 ^ k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
    omega
  · simp only
    have hL : 2 ^ L = 2 ^ (8 * w.out.size) * 2 ^ w.n := by rw [← Nat.pow_add]; congr 1; omega
    rw [hL, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), h3, Nat.mul_comm v]
  · intro k' hk'
    simp only at hk'
    rw [h4 k' hk', add_pow_bit _ _ _ _ (by omega)]

theorem writeFields_spec : ∀ (fs : List (Nat × Nat)) (w : BW) (S L : Nat), WR w S L → w.n < 8 → FieldsOK fs →
    WR (writeFields fs w) (S + 2 ^ L * sval fs) (L + slen fs) ∧ (writeFields fs w).n < 8
  | [], w, S, L, h, hn, _ => by simp [writeFields, sval, slen]; exact ⟨h, hn⟩
  | (v, k) :: fs, w, S, L, h, hn, hf => by
    have hv := hf (v, k) (by simp)
    obtain ⟨h1, h2⟩ := put_spec w S L v k h hn hv.1 hv.2
    have := writeFields_spec fs _ _ _ h1 h2 (fun f hf' => hf f (by simp [hf']))
    simp only [writeFields, sval, slen]
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc L k, ← Nat.mul_assoc, ← Nat.pow_add]
    exact this

theorem finish_spec (w : BW) (S L : Nat) (h : WR w S L) (hn : w.n < 8) :
    w.finish.size = (L + 7) / 8 ∧ ∀ k, k < L → bitOf w.finish k = S / 2 ^ k % 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold BW.finish
  by_cases h0 : w.n = 0
  · rw [if_pos h0]; exact ⟨by omega, fun k hk => h4 k (by omega)⟩
  · rw [if_neg h0]
    refine ⟨by simp only [ByteArray.size_push]; omega, fun k hk => ?_⟩
    by_cases hk' : k < 8 * w.out.size
    · rw [bitOf_push_lt _ _ _ hk', h4 k hk']
    · exact bitOf_push_new _ _ _ _ (by omega) (by omega) h3

theorem bwEmpty_WR : WR bwEmpty 0 0 :=
  ⟨rfl, by decide, by simp [bwEmpty], fun k hk => by simp [bwEmpty] at hk⟩

end Png
