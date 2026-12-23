--@ns VP.Parse
--@component S-PARSE-COMB | substrate/parsers: parser combinators over characters, digits and decimal numbers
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

--@thm bind_ret
theorem bind_ret {α β} (a : α) (f : α → P β) : bind (ret a) f = f a
--@thm ret_bind
theorem ret_bind {α} (p : P α) : bind p ret = p
--@thm bind_assoc
theorem bind_assoc {α β γ} (p : P α) (f : α → P β) (g : β → P γ) :
    bind (bind p f) g = bind p (fun a => bind (f a) g)
--@thm orElse_fail
theorem orElse_fail {α} (p : P α) : orElse fail p = p
--@thm orElse_assoc
theorem orElse_assoc {α} (p q r : P α) : orElse (orElse p q) r = orElse p (orElse q r)
--@thm item_suffix
theorem item_suffix : Suffix item
--@thm sat_suffix
theorem sat_suffix (f : Char → Bool) : Suffix (sat f)
--@thm span_suffix
theorem span_suffix (f : Char → Bool) : Suffix (span f)
--@thm bind_suffix
theorem bind_suffix {α β} (p : P α) (f : α → P β) (hp : Suffix p) (hf : ∀ a, Suffix (f a)) : Suffix (bind p f)
--@thm sat_spec
theorem sat_spec (f : Char → Bool) (s r : List Char) (c : Char) (h : sat f s = some (c, r)) : f c = true ∧ s = c :: r
--@thm span_all
theorem span_all (f : Char → Bool) (s : List Char) (ds r : List Char) (h : span f s = some (ds, r)) :
    ∀ c ∈ ds, f c = true
--@thm span_stop
theorem span_stop (f : Char → Bool) (s ds : List Char) (c : Char) (r : List Char)
    (h : span f s = some (ds, c :: r)) : f c = false
--@thm showNat_digits
theorem showNat_digits (n : Nat) : ∀ c ∈ showNat n, isDigit c = true
--@thm showNat_ne_nil
theorem showNat_ne_nil (n : Nat) : showNat n ≠ []
--@thm digitsVal_append
theorem digitsVal_append (a b : List Char) : digitsVal (a ++ b) = digitsVal a * 10 ^ b.length + digitsVal b
--@thm digitsVal_showNat
theorem digitsVal_showNat (n : Nat) : digitsVal (showNat n) = n
--@thm nat_showNat
theorem nat_showNat (n : Nat) (r : List Char) (h : ∀ c, r.head? = some c → isDigit c = false) :
    nat (showNat n ++ r) = some (n, r)
--@thm sepBy1_suffix
theorem sepBy1_suffix {α} (p : P α) (sep : Char) (fuel : Nat) (hp : Suffix p) : Suffix (sepBy1 p sep fuel)
--@test
#guard nat "1234ab".toList = some (1234, "ab".toList)
#guard nat "x".toList = none
#guard showNat 1070 = "1070".toList
#guard (List.range 2000).all (fun n => nat (showNat n ++ [',']) == some (n, [',']))
#guard (sepBy1 nat ',' 10 "1,22,333;".toList).map (·.1) = some [1, 22, 333]
#guard digitsVal "12".toList = 12
