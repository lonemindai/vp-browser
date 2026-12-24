namespace VP.Cookie

structure Ck where
  name : List Char
  value : List Char
  domain : List Char
  path : List Char
  expires : Nat
  deriving DecidableEq, Repr

def sameKey (a b : Ck) : Bool := a.name == b.name && a.domain == b.domain && a.path == b.path

/-- RFC 6265 §5.1.3: identical, or the host ends with "." ++ domain. -/
def domainMatch (host dom : List Char) : Bool := host == dom || ('.' :: dom).isSuffixOf host

/-- RFC 6265 §5.1.4 (simplified): identical, or cookie path is a prefix ending at a '/' boundary. -/
def pathMatch (req ck : List Char) : Bool :=
  req == ck || (ck.isPrefixOf req && (ck.getLast? == some '/' || (req.drop ck.length).head? == some '/'))

/-- Store a cookie: replace any cookie with the same (name, domain, path); an expired cookie only deletes. -/
def store (now : Nat) (jar : List Ck) (c : Ck) : List Ck :=
  let rest := jar.filter (fun d => !sameKey d c)
  if c.expires ≤ now then rest else rest ++ [c]

def evict (now : Nat) (jar : List Ck) : List Ck := jar.filter (fun d => now < d.expires)

/-- Cookies sent with a request for (host, path) at time `now`. -/
def forRequest (now : Nat) (jar : List Ck) (host path : List Char) : List Ck :=
  jar.filter (fun d => now < d.expires && domainMatch host d.domain && pathMatch path d.path)

def NoDup (jar : List Ck) : Prop := jar.Pairwise (fun a b => sameKey a b = false)


theorem forRequest_sublist (now : Nat) (jar : List Ck) (host path : List Char) : (forRequest now jar host path).Sublist jar :=

  by
  simp_all [forRequest, domainMatch, pathMatch, sameKey]
  <;> omega

end VP.Cookie
