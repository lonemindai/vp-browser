namespace VP.Headers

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


theorem parseLine_line (n v rest : List Char) (hn : Token n) (hv : Value v) (hv0 : v.head? ≠ some ' ') :
    parseLine (line (n, v) ++ rest) = some ((n, v), rest) :=

  by
  simp [parseLine, Token, Value]
  <;> simp_all [line, Token, Value]
  <;> omega

end VP.Headers
