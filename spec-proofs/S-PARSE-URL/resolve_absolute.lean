namespace VP.Url

structure Url where
  https : Bool
  host : List Char
  port : Option Nat
  path : List (List Char)
  query : Option (List Char)
  deriving DecidableEq, Repr

def defaultPort (u : Url) : Nat := if u.https then 443 else 80
def effPort (u : Url) : Nat := u.port.getD (defaultPort u)

/-- Characters allowed in a host or a path segment here (no '/', ':', '?', '#', '.' handled as ordinary). -/
def plain (c : Char) : Bool := c != '/' && c != ':' && c != '?' && c != '#' && c != ' '

def showNat (n : Nat) : List Char :=
  if h : n < 10 then [Char.ofNat (48 + n)] else showNat (n / 10) ++ [Char.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

def joinPath : List (List Char) → List Char
  | [] => ['/']
  | segs => segs.flatMap (fun s => '/' :: s)

def serialize (u : Url) : List Char :=
  (if u.https then "https://".toList else "http://".toList) ++ u.host ++
  (match u.port with | some p => ':' :: showNat p | none => []) ++ joinPath u.path ++
  (match u.query with | some q => '?' :: q | none => [])

/-- RFC 3986 §5.2.4 on segment lists: "." is dropped, ".." pops the last kept segment. -/
def removeDots : List (List Char) → List (List Char) → List (List Char)
  | acc, [] => acc.reverse
  | acc, s :: rest =>
    if s = ['.'] then removeDots acc rest
    else if s = ['.', '.'] then removeDots acc.tail rest
    else removeDots (s :: acc) rest

def normalize (segs : List (List Char)) : List (List Char) := removeDots [] segs

/-- Resolve a relative reference given as (absolute?, segments, query) against a base URL. -/
def resolve (base : Url) (absolute : Bool) (segs : List (List Char)) (q : Option (List Char)) : Url :=
  { base with path := normalize (if absolute then segs else base.path.dropLast ++ segs), query := q }

def NoDots (segs : List (List Char)) : Prop := ∀ s ∈ segs, s ≠ ['.'] ∧ s ≠ ['.', '.']

def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: r => if c = sep then [] :: splitOn sep r else
      match splitOn sep r with
      | x :: xs => (c :: x) :: xs
      | [] => [[c]]


theorem resolve_absolute (b c : Url) (s : List (List Char)) (q : Option (List Char)) (h : b.host = c.host)
    (h2 : b.https = c.https) (h3 : b.port = c.port) : resolve b true s q = resolve c true s q :=
 by
  simp [resolve, NoDots, defaultPort, effPort]
  <;> simp_all [Url, showNat, joinPath, serialize]
  <;> simp_all [removeDots, normalize, splitOn]

end VP.Url
