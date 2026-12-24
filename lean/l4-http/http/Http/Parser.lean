/-!
# A small pure-Lean parser-combinator library (VP-L4)

Core Lean 4 only: no Mathlib, no external parser package, no FFI, no `partial`.
A parser reads a list of bytes and returns either an error message or a value
together with the unread rest of the input.

Every combinator comes with a *printer-facing* lemma of the form
`p (printed ++ rest) = .ok (value, rest)`; the HTTP round-trip theorem
(`Http/RoundTrip.lean`) is assembled from these lemmas and `bind_ok`.
-/

namespace Http

/-- Raw bytes. -/
abbrev Bytes := List UInt8

/-- A parser: input bytes to error, or (value, unread rest). -/
def Parser (α : Type) : Type := Bytes → Except String (α × Bytes)

namespace Parser

variable {α β : Type}

/-- Succeed without reading. -/
@[inline] def pure (a : α) : Parser α := fun s => .ok (a, s)

/-- Fail with a message. -/
@[inline] def fail (e : String) : Parser α := fun _ => .error e

/-- Sequence: run `p`, feed its value to `f`. -/
@[inline] def bind (p : Parser α) (f : α → Parser β) : Parser β := fun s =>
  match p s with
  | .ok (a, s') => f a s'
  | .error e => .error e

/-- Map the value. -/
@[inline] def map (f : α → β) (p : Parser α) : Parser β := p.bind fun a => pure (f a)

/-- Ordered choice: try `p`; if it fails, run `q` on the same input (backtracking). -/
@[inline] def orElse (p q : Parser α) : Parser α := fun s =>
  match p s with
  | .ok r => .ok r
  | .error _ => q s

/-- Lift an `Except` into a parser that reads nothing. -/
@[inline] def lift (e : Except String α) : Parser α := fun s =>
  match e with
  | .ok a => .ok (a, s)
  | .error m => .error m

/-- One byte satisfying `f`. -/
def satisfy (f : UInt8 → Bool) (what : String) : Parser UInt8 := fun s =>
  match s with
  | c :: t => if f c then .ok (c, t) else .error ("expected " ++ what)
  | [] => .error ("unexpected end of input, expected " ++ what)

/-- Exactly the byte `b`. -/
def byte (b : UInt8) : Parser Unit := fun s =>
  match s with
  | c :: t => if c == b then .ok ((), t) else .error s!"expected byte {b}"
  | [] => .error s!"unexpected end of input, expected byte {b}"

/-- Exactly the byte string `l`. -/
def lit : Bytes → Parser Unit
  | [] => pure ()
  | b :: bs => (byte b).bind fun _ => lit bs

/-- Tail-recursive worker of `takeWhile`. -/
def takeWhileAux (f : UInt8 → Bool) : Bytes → Bytes → Bytes × Bytes
  | acc, [] => (acc.reverse, [])
  | acc, c :: t => if f c then takeWhileAux f (c :: acc) t else (acc.reverse, c :: t)

/-- The longest prefix whose bytes all satisfy `f` (possibly empty). -/
def takeWhile (f : UInt8 → Bool) : Parser Bytes := fun s => .ok (takeWhileAux f [] s)

/-- Like `takeWhile`, but at least one byte. -/
def takeWhile1 (f : UInt8 → Bool) (what : String) : Parser Bytes := fun s =>
  match takeWhileAux f [] s with
  | ([], _) => .error ("expected " ++ what)
  | (x :: xs, r) => .ok (x :: xs, r)

/-- Tail-recursive worker of `takeN`. -/
def takeNAux : Nat → Bytes → Bytes → Except String (Bytes × Bytes)
  | 0, acc, s => .ok (acc.reverse, s)
  | _ + 1, _, [] => .error "unexpected end of input inside a counted body"
  | n + 1, acc, c :: t => takeNAux n (c :: acc) t

/-- Exactly `n` bytes, whatever they are. -/
def takeN (n : Nat) : Parser Bytes := fun s => takeNAux n [] s

/-- All remaining input. -/
def takeAll : Parser Bytes := fun s => .ok (s, [])

/-- Fuel-bounded worker of `many`. -/
def manyAux (p : Parser α) : Nat → List α → Parser (List α)
  | 0, acc => fun s => .ok (acc.reverse, s)
  | n + 1, acc => fun s =>
    match p s with
    | .ok (a, s') => manyAux p n (a :: acc) s'
    | .error _ => .ok (acc.reverse, s)

/-- Zero or more `p`, stopping (without consuming) at the first failure.
Fuel is the input length, so this is structurally total; a `p` that always
consumes at least one byte can never run out of fuel. -/
def many (p : Parser α) : Parser (List α) := fun s => manyAux p s.length [] s

/-! ## Lemmas -/

theorem bind_ok {p : Parser α} {f : α → Parser β} {s : Bytes} {a : α} {s' : Bytes}
    (h : p s = .ok (a, s')) : p.bind f s = f a s' := by
  simp [bind, h]

theorem bind_err {p : Parser α} {f : α → Parser β} {s : Bytes} {e : String}
    (h : p s = .error e) : p.bind f s = .error e := by
  simp [bind, h]

theorem pure_eq (a : α) (s : Bytes) : pure a s = .ok (a, s) := rfl

theorem map_ok {p : Parser α} {f : α → β} {s : Bytes} {a : α} {s' : Bytes}
    (h : p s = .ok (a, s')) : map f p s = .ok (f a, s') := by
  simp [map, bind, h, pure]

theorem orElse_ok {p q : Parser α} {s : Bytes} {r : α × Bytes}
    (h : p s = .ok r) : orElse p q s = .ok r := by
  simp [orElse, h]

theorem lift_ok (a : α) (s : Bytes) : lift (.ok a) s = .ok (a, s) := rfl

theorem satisfy_ok {f : UInt8 → Bool} {w : String} {c : UInt8} {s : Bytes}
    (h : f c = true) : satisfy f w (c :: s) = .ok (c, s) := by
  simp [satisfy, h]

theorem byte_ok (b : UInt8) (s : Bytes) : byte b (b :: s) = .ok ((), s) := by
  simp [byte]

theorem byte_err {b c : UInt8} {s : Bytes} (h : c ≠ b) : ∃ e, byte b (c :: s) = .error e := by
  simp [byte, h]

theorem lit_ok (l s : Bytes) : lit l (l ++ s) = .ok ((), s) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    show (byte b).bind (fun _ => lit bs) (b :: (bs ++ s)) = _
    rw [bind_ok (byte_ok b _)]
    exact ih

theorem takeWhileAux_ok (f : UInt8 → Bool) (acc xs ys : Bytes)
    (hx : ∀ x ∈ xs, f x = true)
    (hy : ∀ y t, ys = y :: t → f y = false) :
    takeWhileAux f acc (xs ++ ys) = (acc.reverse ++ xs, ys) := by
  induction xs generalizing acc with
  | nil =>
    cases ys with
    | nil => simp [takeWhileAux]
    | cons y t => simp [takeWhileAux, hy y t rfl]
  | cons x xs ih =>
    have hfx : f x = true := hx x (by simp)
    have hx' : ∀ z ∈ xs, f z = true := fun z hz => hx z (by simp [hz])
    simp only [List.cons_append, takeWhileAux, hfx, ite_true]
    rw [ih (x :: acc) hx']
    simp

/-- `takeWhile` reads exactly a maximal block `xs` when the next byte stops it. -/
theorem takeWhile_ok (f : UInt8 → Bool) (xs ys : Bytes)
    (hx : ∀ x ∈ xs, f x = true)
    (hy : ∀ y t, ys = y :: t → f y = false) :
    takeWhile f (xs ++ ys) = .ok (xs, ys) := by
  simp [takeWhile, takeWhileAux_ok f [] xs ys hx hy]

theorem takeWhile1_ok (f : UInt8 → Bool) (w : String) (xs ys : Bytes)
    (hne : xs ≠ [])
    (hx : ∀ x ∈ xs, f x = true)
    (hy : ∀ y t, ys = y :: t → f y = false) :
    takeWhile1 f w (xs ++ ys) = .ok (xs, ys) := by
  unfold takeWhile1
  rw [takeWhileAux_ok f [] xs ys hx hy]
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs => simp

theorem takeWhile1_err (f : UInt8 → Bool) (w : String) (c : UInt8) (s : Bytes)
    (h : f c = false) : ∃ e, takeWhile1 f w (c :: s) = .error e := by
  simp [takeWhile1, takeWhileAux, h]

theorem takeNAux_ok (acc d s : Bytes) :
    takeNAux d.length acc (d ++ s) = .ok (acc.reverse ++ d, s) := by
  induction d generalizing acc with
  | nil => simp [takeNAux]
  | cons c d ih =>
    simp only [List.length_cons, List.cons_append, takeNAux]
    rw [ih (c :: acc)]
    simp

/-- `takeN n` reads exactly a block of length `n`. -/
theorem takeN_ok (n : Nat) (d s : Bytes) (h : d.length = n) :
    takeN n (d ++ s) = .ok (d, s) := by
  subst h
  simp [takeN, takeNAux_ok]

theorem takeAll_ok (s : Bytes) : takeAll s = .ok (s, []) := rfl

/-- Generic round-trip lemma for `many`: if `p` reads back each printed item
whatever follows it, and fails on what follows the list, then `manyAux` with
enough fuel reads back exactly the list. -/
theorem manyAux_ok {γ : Type} (p : Parser γ) (pr : γ → Bytes) (P : γ → Prop)
    (hp : ∀ x, P x → ∀ r, p (pr x ++ r) = .ok (x, r))
    (rest : Bytes) (hstop : ∃ e, p rest = .error e) :
    ∀ (xs : List γ) (n : Nat) (acc : List γ), (∀ x ∈ xs, P x) → xs.length ≤ n →
      manyAux p n acc ((xs.map pr).flatten ++ rest) = .ok (acc.reverse ++ xs, rest) := by
  intro xs
  induction xs with
  | nil =>
    intro n acc _ _
    obtain ⟨e, he⟩ := hstop
    cases n with
    | zero => simp [manyAux]
    | succ n => simp [manyAux, he]
  | cons x xs ih =>
    intro n acc hP hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have hx : P x := hP x (by simp)
      have hxs : ∀ y ∈ xs, P y := fun y hy => hP y (by simp [hy])
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, manyAux]
      rw [hp x hx]
      simp only
      rw [ih n (x :: acc) hxs (by simp at hn; omega)]
      simp

theorem many_ok {γ : Type} (p : Parser γ) (pr : γ → Bytes) (P : γ → Prop)
    (hp : ∀ x, P x → ∀ r, p (pr x ++ r) = .ok (x, r))
    (rest : Bytes) (hstop : ∃ e, p rest = .error e)
    (xs : List γ) (hP : ∀ x ∈ xs, P x)
    (hlen : xs.length ≤ ((xs.map pr).flatten ++ rest).length) :
    many p ((xs.map pr).flatten ++ rest) = .ok (xs, rest) := by
  unfold many
  rw [manyAux_ok p pr P hp rest hstop xs _ [] hP hlen]
  simp

end Parser
end Http
