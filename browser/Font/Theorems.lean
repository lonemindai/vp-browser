import Font.Face

/-!
# VP-B3: the `.hex` loader's fuel never binds (bar 2)

`hexLines` is structurally recursive on a fuel argument (`loadHex` passes input size + 1) and
stops early if a line does not advance. These theorems show neither cut-off is ever taken:

* `skipLine_ge`, `skipLine_adv` : the next-line index never moves backwards, and moves forward
  whenever there is input left;
* `hexLine_adv` : so every parsed line advances the position;
* `hexLines_fuel` : with fuel larger than the bytes left, one more unit of fuel gives the same
  result, so `loadHex`'s fuel (size + 1 from position 0) reads the whole file.
-/

namespace Font

theorem skipLine_ge (b : ByteArray) : ∀ (f i : Nat), i ≤ skipLine b f i
  | 0, i => by simp [skipLine]
  | f+1, i => by
    unfold skipLine
    split
    · split
      · omega
      · exact Nat.le_trans (Nat.le_succ i) (skipLine_ge b f (i + 1))
    · exact Nat.le_refl i

theorem skipLine_adv (b : ByteArray) (f i : Nat) (h : i < b.size) : i < skipLine b (f + 1) i := by
  unfold skipLine
  split
  · split
    · omega
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (skipLine_ge b f (i + 1))
  · contradiction

theorem hexLine_snd (want : Nat → Bool) (b : ByteArray) (i : Nat) (acc : LoadAcc) :
    (hexLine want b i acc).2 = skipLine b (b.size + 1) i := by
  unfold hexLine
  simp only []
  repeat' split
  all_goals rfl

theorem hexLine_adv (want : Nat → Bool) (b : ByteArray) (i : Nat) (acc : LoadAcc)
    (h : i < b.size) : i < (hexLine want b i acc).2 := by
  rw [hexLine_snd]
  exact skipLine_adv b b.size i h

/-- **The loader's fuel never binds.** With more fuel than bytes left, one more unit of fuel
changes nothing. -/
theorem hexLines_fuel (want : Nat → Bool) (b : ByteArray) :
    ∀ (f i : Nat) (acc : LoadAcc), b.size - i < f →
      hexLines want b f i acc = hexLines want b (f + 1) i acc
  | 0, i, acc, h => absurd h (Nat.not_lt_zero _)
  | f+1, i, acc, h => by
    by_cases hi : i < b.size
    · have ha := hexLine_adv want b i acc hi
      have ih := hexLines_fuel want b f (hexLine want b i acc).2 (hexLine want b i acc).1 (by omega)
      conv => lhs; unfold hexLines
      conv => rhs; unfold hexLines
      simp only [hi, ite_true]
      have hn : ¬ (hexLine want b i acc).2 ≤ i := Nat.not_le_of_lt ha
      simp only [hn, ite_false]
      exact ih
    · conv => lhs; unfold hexLines
      conv => rhs; unfold hexLines
      simp [hi]

/-- Corollary: `loadHex`'s fuel (input size + 1 from position 0) equals the result with any
larger fuel. -/
theorem hexLines_fuel_any (want : Nat → Bool) (b : ByteArray) (acc : LoadAcc) :
    ∀ k, hexLines want b (b.size + 1) 0 acc = hexLines want b (b.size + 1 + k) 0 acc
  | 0 => rfl
  | k+1 => by
    rw [hexLines_fuel_any want b acc k]
    exact hexLines_fuel want b (b.size + 1 + k) 0 acc (by omega)

end Font
