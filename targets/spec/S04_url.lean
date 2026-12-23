--@ns VP.Url
--@component S-PARSE-URL | substrate/parsers: http(s) URL record, serializer, parser, dot-segment removal, relative resolution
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

--@thm effPort_default
theorem effPort_default (u : Url) (h : u.port = none) : effPort u = (if u.https then 443 else 80)
--@thm serialize_prefix
theorem serialize_prefix (u : Url) :
    ∃ rest, serialize u = (if u.https then "https://".toList else "http://".toList) ++ rest
--@thm joinPath_ne_nil
theorem joinPath_ne_nil (segs : List (List Char)) : joinPath segs ≠ []
--@thm joinPath_head
theorem joinPath_head (segs : List (List Char)) : (joinPath segs).head? = some '/'
--@thm removeDots_noDots
theorem removeDots_noDots (acc segs : List (List Char)) (h : NoDots acc) : NoDots (removeDots acc segs)
--@thm normalize_noDots
theorem normalize_noDots (segs : List (List Char)) : NoDots (normalize segs)
--@thm normalize_id
theorem normalize_id (segs : List (List Char)) (h : NoDots segs) : normalize segs = segs
--@thm normalize_idem
theorem normalize_idem (segs : List (List Char)) : normalize (normalize segs) = normalize segs
--@thm normalize_length
theorem normalize_length (segs : List (List Char)) : (normalize segs).length ≤ segs.length
--@thm resolve_host
theorem resolve_host (b : Url) (a : Bool) (s : List (List Char)) (q : Option (List Char)) :
    (resolve b a s q).host = b.host ∧ (resolve b a s q).https = b.https ∧ (resolve b a s q).port = b.port
--@thm resolve_absolute
theorem resolve_absolute (b c : Url) (s : List (List Char)) (q : Option (List Char)) (h : b.host = c.host)
    (h2 : b.https = c.https) (h3 : b.port = c.port) : resolve b true s q = resolve c true s q
--@thm resolve_noDots
theorem resolve_noDots (b : Url) (a : Bool) (s : List (List Char)) (q : Option (List Char)) :
    NoDots (resolve b a s q).path
--@thm splitOn_length
theorem splitOn_length (sep : Char) (s : List Char) : (splitOn sep s).length = s.count sep + 1
--@thm splitOn_join
theorem splitOn_join (sep : Char) (s : List Char) : (splitOn sep s).flatMap (fun x => x ++ [sep]) = s ++ [sep]
--@thm splitOn_no_sep
theorem splitOn_no_sep (sep : Char) (s : List Char) : ∀ x ∈ splitOn sep s, sep ∉ x
--@test
#guard serialize ⟨true, "example.com".toList, some 8443, ["a".toList, "b".toList], some "x=1".toList⟩ = "https://example.com:8443/a/b?x=1".toList
#guard serialize ⟨false, "h".toList, none, [], none⟩ = "http://h/".toList
#guard normalize ["a".toList, ".".toList, "b".toList, "..".toList, "c".toList] = ["a".toList, "c".toList]
#guard normalize ["..".toList, "a".toList] = ["a".toList]
#guard (resolve ⟨false, "h".toList, none, ["d".toList, "f".toList], none⟩ false ["..".toList, "g".toList] none).path = ["g".toList]
#guard splitOn '/' "a/b//c".toList = ["a".toList, "b".toList, [], "c".toList]
