namespace VP.Str

def isWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\x0c'

def trimL (s : List Char) : List Char := s.dropWhile isWs
def trimR (s : List Char) : List Char := (s.reverse.dropWhile isWs).reverse
def trim (s : List Char) : List Char := trimR (trimL s)

def lowerC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def eqIgnoreCase (a b : List Char) : Bool := a.map lowerC == b.map lowerC

/-- Split on ASCII whitespace, dropping empty pieces (HTML "split a string on ASCII whitespace"). -/
def words : List Char → List (List Char)
  | [] => []
  | c :: cs =>
    if isWs c then words cs else
    match words cs with
    | w :: ws => if cs.head?.map isWs == some false then (c :: w) :: ws else [c] :: w :: ws
    | [] => [[c]]


theorem words_ws (s : List Char) (h : ∀ c ∈ s, isWs c = true) : words s = [] :=

  by
  have h' : words s = [] := by
    induction s
    all_goals simp_all [words, isWs, trimL, trimR, trim]
  exact h'

end VP.Str
