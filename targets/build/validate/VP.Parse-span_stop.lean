namespace VP.Parse

def P (α : Type) := List Char → Option (α × List Char)

def ret {α} (a : α) : P α := fun s => some (a, s)
def bind {α β} (p : P α) (f : α → P β) : P β := fun s =>
  match p s with
  | some (a, r) => f a r
  | none => none
def fail {α} : P α := fun _ => none
def orElse {α} (p q : P α) : P α := fun s =>
  match p s with
  | some x => some x
  | none => q s
def item : P Char := fun s =>
  match s with
  | c :: r => some (c, r)
  | [] => none
def sat (f : Char → Bool) : P Char := fun s =>
  match s with
  | c :: r => if f c then some (c, r) else none
  | [] => none

/-- Longest prefix whose characters satisfy `f` (the `many (sat f)` of a char class). -/
def span (f : Char → Bool) : P (List Char) := fun s => some (s.takeWhile f, s.dropWhile f)

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def digitsVal (ds : List Char) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0

/-- A decimal natural number: one or more digits. -/
def nat : P Nat := fun s =>
  match span isDigit s with
  | some ([], _) => none
  | some (ds, r) => some (digitsVal ds, r)
  | none => none

/-- Decimal digits of a natural number, most significant first. -/
def showNat (n : Nat) : List Char :=
  if h : n < 10 then [Char.ofNat (48 + n)] else showNat (n / 10) ++ [Char.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

/-- `sepBy1 p sep` with fuel bounded by the input length. -/
def sepBy1 {α} (p : P α) (sep : Char) : Nat → P (List α)
  | 0 => fun _ => none
  | fuel + 1 => fun s =>
    match p s with
    | none => none
    | some (a, r) =>
      match r with
      | c :: r' => if c = sep then
          match sepBy1 p sep fuel r' with
          | some (as, r'') => some (a :: as, r'')
          | none => some ([a], r)
        else some ([a], r)
      | [] => some ([a], [])

/-- A parser is consuming-or-failing when every success leaves a suffix of the input. -/
def Suffix {α} (p : P α) : Prop := ∀ s a r, p s = some (a, r) → ∃ pre, s = pre ++ r


theorem span_stop (f : Char → Bool) (s ds : List Char) (c : Char) (r : List Char)
    (h : span f s = some (ds, c :: r)) : f c = false :=
  by sorry

end VP.Parse
