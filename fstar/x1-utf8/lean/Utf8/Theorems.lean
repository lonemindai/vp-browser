import Utf8.Spec
/-! VP-X1 Lean side, proved against the Lean model of the spec (`Utf8.Spec.valid`, GENERATED from Utf8.spec).
A Lean DFA (`Utf8.Model.dfaValid`, the same 9-state table as the Low* `step`) is proved equal to the spec,
by the same argument as the F* proof of the Low* code (`acc` invariant, one-step lemma, end lemma).
Nothing here mentions the C: the C is reached only by FFI and is tested, not proved, on this side. -/
namespace Utf8.Model
open Utf8.Spec

def inr (x lo hi : Nat) : Bool := decide (lo ≤ x) && decide (x ≤ hi)

/-- The DFA step: the same table as `Utf8.Low.step` (states as in x1/fstar/Utf8.Low.fst). -/
def step (q b : Nat) : Nat :=
  if q = 0 then
    if b ≤ 0x7F then 0
    else if inr b 0xC2 0xDF then 1
    else if b = 0xE0 then 4
    else if inr b 0xE1 0xEC || inr b 0xEE 0xEF then 2
    else if b = 0xED then 5
    else if b = 0xF0 then 6
    else if inr b 0xF1 0xF3 then 3
    else if b = 0xF4 then 7
    else 8
  else if q = 1 then (if inr b 0x80 0xBF then 0 else 8)
  else if q = 2 then (if inr b 0x80 0xBF then 1 else 8)
  else if q = 3 then (if inr b 0x80 0xBF then 2 else 8)
  else if q = 4 then (if inr b 0xA0 0xBF then 1 else 8)
  else if q = 5 then (if inr b 0x80 0x9F then 1 else 8)
  else if q = 6 then (if inr b 0x90 0xBF then 2 else 8)
  else if q = 7 then (if inr b 0x80 0x8F then 2 else 8)
  else 8

/-- Run the DFA over `s[i..]` (tail-recursive: constant stack on any input length). -/
def run (q : Nat) (s : ByteArray) (i : Nat) : Nat :=
  if h : i < s.size then run (step q (s[i]!).toNat) s (i + 1) else q
termination_by s.size - i

def dfaValid (s : ByteArray) : Bool := run 0 s 0 == 0

/-- `acc q s i`: in DFA state `q`, the rest `s[i..]` completes to well-formed UTF-8 (in the spec's terms). -/
def acc (q : Nat) (s : ByteArray) (i : Nat) : Bool :=
  if q = 0 then valid_from s i
  else if q = 1 then decide (i + 1 ≤ s.size) && inr ((s[i]!).toNat) 0x80 0xBF && valid_from s (i + 1)
  else if q = 2 then decide (i + 2 ≤ s.size) && inr ((s[i]!).toNat) 0x80 0xBF && inr ((s[i + 1]!).toNat) 0x80 0xBF && valid_from s (i + 2)
  else if q = 3 then decide (i + 3 ≤ s.size) && inr ((s[i]!).toNat) 0x80 0xBF && inr ((s[i + 1]!).toNat) 0x80 0xBF && inr ((s[i + 2]!).toNat) 0x80 0xBF && valid_from s (i + 3)
  else if q = 4 then decide (i + 2 ≤ s.size) && inr ((s[i]!).toNat) 0xA0 0xBF && inr ((s[i + 1]!).toNat) 0x80 0xBF && valid_from s (i + 2)
  else if q = 5 then decide (i + 2 ≤ s.size) && inr ((s[i]!).toNat) 0x80 0x9F && inr ((s[i + 1]!).toNat) 0x80 0xBF && valid_from s (i + 2)
  else if q = 6 then decide (i + 3 ≤ s.size) && inr ((s[i]!).toNat) 0x90 0xBF && inr ((s[i + 1]!).toNat) 0x80 0xBF && inr ((s[i + 2]!).toNat) 0x80 0xBF && valid_from s (i + 3)
  else if q = 7 then decide (i + 3 ≤ s.size) && inr ((s[i]!).toNat) 0x80 0x8F && inr ((s[i + 1]!).toNat) 0x80 0xBF && inr ((s[i + 2]!).toNat) 0x80 0xBF && valid_from s (i + 3)
  else false

theorem step_le (q b : Nat) : step q b ≤ 8 := by
  unfold step; repeat (first | omega | split)

theorem valid_from_end (s : ByteArray) (i : Nat) (h : s.size ≤ i) : valid_from s i = true := by
  rw [valid_from]; simp [h]

/-- End of input: accepted iff the DFA is at a boundary. -/
theorem end_lemma (q : Nat) (s : ByteArray) (i : Nat) (h : s.size ≤ i) : acc q s i = (q == 0) := by
  unfold acc
  by_cases h0 : q = 0
  · subst h0; simp [valid_from_end s i h]
  · have h1 : decide (i + 1 ≤ s.size) = false := by simp; omega
    have h2 : decide (i + 2 ≤ s.size) = false := by simp; omega
    have h3 : decide (i + 3 ≤ s.size) = false := by simp; omega
    simp only [h1, h2, h3, Bool.false_and, ite_self]
    simp [h0]

/-- One byte: `acc` before the byte equals `acc` after the DFA step. -/
theorem step_lemma (q : Nat) (hq : q ≤ 8) (s : ByteArray) (i : Nat) (hi : i < s.size) :
    acc q s i = acc (step q (s[i]!).toNat) s (i + 1) := by
  have hn : ¬ s.size ≤ i := by omega
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8) with
    h | h | h | h | h | h | h | h | h <;> subst h <;>
  · simp only [step, ↓reduceIte, Nat.reduceEqDiff]
    repeat' split
    all_goals
      simp only [acc, valid_from.eq_1 s i, hn, ↓reduceIte, Nat.reduceEqDiff, Nat.add_assoc, Nat.reduceAdd,
        Nat.add_zero, inr] at * <;> grind

/-- The DFA run decides `acc` (induction on the number of bytes left). -/
theorem run_acc (s : ByteArray) : ∀ (k i q : Nat), s.size - i = k → q ≤ 8 → acc q s i = (run q s i == 0) := by
  intro k
  induction k with
  | zero =>
    intro i q hk hq
    have h : ¬ i < s.size := by omega
    rw [run, dite_eq_right_of_eq_false (eq_false h), end_lemma q s i (by omega)]
  | succ k ih =>
    intro i q hk hq
    have h : i < s.size := by omega
    rw [run, dite_eq_left_of_eq_true (eq_true h), step_lemma q hq s i h]
    exact ih (i + 1) _ (by omega) (step_le _ _)

/-- The Lean DFA equals the spec on every byte array. -/
theorem dfaValid_eq_valid (s : ByteArray) : dfaValid s = valid s := by
  have := run_acc s (s.size - 0) 0 0 rfl (by omega)
  unfold dfaValid valid; rw [← this]; rfl

end Utf8.Model
