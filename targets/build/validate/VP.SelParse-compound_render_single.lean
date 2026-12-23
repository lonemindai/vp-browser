namespace VP.SelParse

inductive Simple where
  | tag (t : List Char)
  | cls (c : List Char)
  | id (i : List Char)
  | univ
  deriving DecidableEq, Repr

def identC (c : Char) : Bool := c.isAlphanum || c = '-' || c = '_'

/-- One simple selector at the head of the input. -/
def simple : List Char → Option (Simple × List Char)
  | '*' :: r => some (.univ, r)
  | '.' :: r => let n := r.takeWhile identC; if n = [] then none else some (.cls n, r.dropWhile identC)
  | '#' :: r => let n := r.takeWhile identC; if n = [] then none else some (.id n, r.dropWhile identC)
  | s => let n := s.takeWhile identC; if n = [] then none else some (.tag n, s.dropWhile identC)

/-- A compound: one or more simple selectors with no space between them (fuel = input length). -/
def compound : Nat → List Char → Option (List Simple × List Char)
  | 0, _ => none
  | fuel + 1, s => match simple s with
    | none => none
    | some (x, r) => match compound fuel r with
      | some (xs, r') => some (x :: xs, r')
      | none => some ([x], r)

/-- A selector: compounds separated by single spaces (descendant combinator). -/
def selector : Nat → List Char → Option (List (List Simple))
  | 0, _ => none
  | fuel + 1, s => match compound s.length s with
    | none => none
    | some (c, []) => some [c]
    | some (c, ' ' :: r) => (selector fuel r).map (c :: ·)
    | some _ => none

def renderS : Simple → List Char
  | .tag t => t
  | .cls c => '.' :: c
  | .id i => '#' :: i
  | .univ => ['*']

def renderC (c : List Simple) : List Char := c.flatMap renderS

def Ident (n : List Char) : Prop := n ≠ [] ∧ ∀ c ∈ n, identC c = true
def Good : Simple → Prop
  | .tag t => Ident t
  | .cls c => Ident c
  | .id i => Ident i
  | .univ => True


theorem compound_render_single (x : Simple) (hx : Good x) (r : List Char) (hr : r.head? = some ' ') (fuel : Nat) :
    compound (fuel + 1) (renderS x ++ r) = some ([x], r) :=
  by sorry

end VP.SelParse
