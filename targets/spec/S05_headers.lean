--@ns VP.Headers
--@component S-HTTP-HEADERS | substrate/HTTP: header fields, ASCII case-insensitive names, lookup/set/remove, field-line serialization
def lowerC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def lower (s : List Char) : List Char := s.map lowerC

abbrev Fields := List (List Char × List Char)

/-- First value whose name matches case-insensitively. -/
def get (h : Fields) (name : List Char) : Option (List Char) :=
  (h.find? (fun p => lower p.1 == lower name)).map (·.2)

def remove (h : Fields) (name : List Char) : Fields := h.filter (fun p => lower p.1 != lower name)

/-- Replace every field of that name by one field at the end. -/
def set (h : Fields) (name v : List Char) : Fields := remove h name ++ [(name, v)]

/-- Append a field (repeated names allowed, as on the wire). -/
def add (h : Fields) (name v : List Char) : Fields := h ++ [(name, v)]

/-- All values of a name, in order (combined later with ", "). -/
def getAll (h : Fields) (name : List Char) : List (List Char) :=
  (h.filter (fun p => lower p.1 == lower name)).map (·.2)

def line (p : List Char × List Char) : List Char := p.1 ++ [':', ' '] ++ p.2 ++ ['\r', '\n']
def serialize (h : Fields) : List Char := h.flatMap line

/-- A field name token here: non-empty, no ':' and no CR/LF/space. -/
def Token (s : List Char) : Prop := s ≠ [] ∧ ∀ c ∈ s, c ≠ ':' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ' '
def Value (s : List Char) : Prop := ∀ c ∈ s, c ≠ '\r' ∧ c ≠ '\n'

/-- Parse one field line: name up to ':', skip one optional space, value up to CRLF. -/
def parseLine (s : List Char) : Option ((List Char × List Char) × List Char) :=
  let name := s.takeWhile (· != ':')
  match s.dropWhile (· != ':') with
  | ':' :: r =>
    let r := match r with | ' ' :: r' => r' | _ => r
    let v := r.takeWhile (· != '\r')
    match r.dropWhile (· != '\r') with
    | '\r' :: '\n' :: rest => if name = [] then none else some ((name, v), rest)
    | _ => none
  | _ => none

--@thm lowerC_idem
theorem lowerC_idem (c : Char) : lowerC (lowerC c) = lowerC c
--@thm lower_idem
theorem lower_idem (s : List Char) : lower (lower s) = lower s
--@thm lower_length
theorem lower_length (s : List Char) : (lower s).length = s.length
--@thm get_set
theorem get_set (h : Fields) (n v : List Char) : get (set h n v) n = some v
--@thm get_set_other
theorem get_set_other (h : Fields) (n m v : List Char) (hn : lower n ≠ lower m) : get (set h n v) m = get h m
--@thm get_remove
theorem get_remove (h : Fields) (n : List Char) : get (remove h n) n = none
--@thm get_case
theorem get_case (h : Fields) (n m : List Char) (hn : lower n = lower m) : get h n = get h m
--@thm set_set
theorem set_set (h : Fields) (n v w : List Char) : set (set h n v) n w = set h n w
--@thm getAll_add
theorem getAll_add (h : Fields) (n v : List Char) : getAll (add h n v) n = getAll h n ++ [v]
--@thm getAll_set
theorem getAll_set (h : Fields) (n v : List Char) : getAll (set h n v) n = [v]
--@thm get_getAll
theorem get_getAll (h : Fields) (n : List Char) : get h n = (getAll h n).head?
--@thm remove_length
theorem remove_length (h : Fields) (n : List Char) : (remove h n).length ≤ h.length
--@thm serialize_append
theorem serialize_append (a b : Fields) : serialize (a ++ b) = serialize a ++ serialize b
--@thm parseLine_line
theorem parseLine_line (n v rest : List Char) (hn : Token n) (hv : Value v) (hv0 : v.head? ≠ some ' ') :
    parseLine (line (n, v) ++ rest) = some ((n, v), rest)
--@test
#guard get [("Content-Type".toList, "text/html".toList)] "content-type".toList = some "text/html".toList
#guard getAll (add (add [] "A".toList "1".toList) "a".toList "2".toList) "A".toList = ["1".toList, "2".toList]
#guard parseLine ("Host: x.y\r\nZ".toList) = some (("Host".toList, "x.y".toList), ['Z'])
#guard lower "AbZ".toList = "abz".toList
