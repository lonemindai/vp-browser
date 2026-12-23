--@ns VP.Str
--@component S-STR-UTIL | substrate/strings: ASCII whitespace trim, split, ASCII case-insensitive compare, prefix/suffix tests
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

--@thm trimL_idem
theorem trimL_idem (s : List Char) : trimL (trimL s) = trimL s
--@thm trimR_idem
theorem trimR_idem (s : List Char) : trimR (trimR s) = trimR s
--@thm trim_idem
theorem trim_idem (s : List Char) : trim (trim s) = trim s
--@thm trim_length
theorem trim_length (s : List Char) : (trim s).length ≤ s.length
--@thm trimL_head
theorem trimL_head (s : List Char) (c : Char) (h : (trimL s).head? = some c) : isWs c = false
--@thm trimR_last
theorem trimR_last (s : List Char) (c : Char) (h : (trimR s).getLast? = some c) : isWs c = false
--@thm trim_ws
theorem trim_ws (s : List Char) (h : ∀ c ∈ s, isWs c = true) : trim s = []
--@thm trim_noWs
theorem trim_noWs (s : List Char) (h : ∀ c ∈ s, isWs c = false) : trim s = s
--@thm lowerC_idem
theorem lowerC_idem (c : Char) : lowerC (lowerC c) = lowerC c
--@thm eqIgnoreCase_refl
theorem eqIgnoreCase_refl (a : List Char) : eqIgnoreCase a a = true
--@thm eqIgnoreCase_symm
theorem eqIgnoreCase_symm (a b : List Char) : eqIgnoreCase a b = eqIgnoreCase b a
--@thm eqIgnoreCase_trans
theorem eqIgnoreCase_trans (a b c : List Char) (h1 : eqIgnoreCase a b = true) (h2 : eqIgnoreCase b c = true) :
    eqIgnoreCase a c = true
--@thm eqIgnoreCase_length
theorem eqIgnoreCase_length (a b : List Char) (h : eqIgnoreCase a b = true) : a.length = b.length
--@thm words_nonempty
theorem words_nonempty (s : List Char) : ∀ w ∈ words s, w ≠ []
--@thm words_no_ws
theorem words_no_ws (s : List Char) : ∀ w ∈ words s, ∀ c ∈ w, isWs c = false
--@thm words_ws
theorem words_ws (s : List Char) (h : ∀ c ∈ s, isWs c = true) : words s = []
--@thm words_flatten
theorem words_flatten (s : List Char) : (words s).flatten = s.filter (fun c => !isWs c)
--@test
#guard trim "  a b \n".toList = "a b".toList
#guard words "  ab  c\td ".toList = ["ab".toList, "c".toList, "d".toList]
#guard eqIgnoreCase "Content-TYPE".toList "content-type".toList = true
#guard words "x".toList = [['x']]
