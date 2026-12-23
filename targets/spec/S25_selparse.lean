--@ns VP.SelParse
--@component L-CSS-SELECTOR-PARSE | engine: CSS selector syntax (type, .class, #id, *, descendant whitespace) parsed into selector records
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

--@thm simple_suffix
theorem simple_suffix (s r : List Char) (x : Simple) (h : simple s = some (x, r)) : r.length < s.length
--@thm simple_render
theorem simple_render (x : Simple) (r : List Char) (hx : Good x) (hr : ∀ c, r.head? = some c → identC c = false) :
    simple (renderS x ++ r) = some (x, r)
--@thm compound_ne_nil
theorem compound_ne_nil (fuel : Nat) (s r : List Char) (c : List Simple) (h : compound fuel s = some (c, r)) : c ≠ []
--@thm compound_suffix
theorem compound_suffix (fuel : Nat) (s r : List Char) (c : List Simple) (h : compound fuel s = some (c, r)) : r.length < s.length
--@thm compound_tag_first
theorem compound_tag_first (t : List Char) (ht : Ident t) : compound (t.length + 1) t = some ([.tag t], [])
--@thm compound_render_single
theorem compound_render_single (x : Simple) (hx : Good x) (r : List Char) (hr : r.head? = some ' ') (fuel : Nat) :
    compound (fuel + 1) (renderS x ++ r) = some ([x], r)
--@thm selector_single
theorem selector_single (fuel : Nat) (t : List Char) (ht : Ident t) : selector (fuel + 1) t = some [[.tag t]]
--@thm selector_ne_nil
theorem selector_ne_nil (fuel : Nat) (s : List Char) (cs : List (List Simple)) (h : selector fuel s = some cs) : cs ≠ []
--@thm selector_compounds_ne_nil
theorem selector_compounds_ne_nil (fuel : Nat) (s : List Char) (cs : List (List Simple)) (h : selector fuel s = some cs) :
    ∀ c ∈ cs, c ≠ []
--@test
#guard selector 10 "div p.note".toList = some [[.tag "div".toList], [.tag "p".toList, .cls "note".toList]]
#guard selector 10 "#main *".toList = some [[.id "main".toList], [.univ]]
#guard selector 10 "a..b".toList = none
#guard selector 10 "ul  li".toList = none
#guard compound 5 "a.b#c d".toList = some ([.tag ['a'], .cls ['b'], .id ['c']], " d".toList)
