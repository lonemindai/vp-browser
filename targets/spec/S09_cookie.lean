--@ns VP.Cookie
--@component S-STATE-COOKIE | browser state: RFC 6265 cookie store (domain-match, path-match, set/replace/expire, request header)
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

--@thm domainMatch_refl
theorem domainMatch_refl (h : List Char) : domainMatch h h = true
--@thm pathMatch_refl
theorem pathMatch_refl (p : List Char) : pathMatch p p = true
--@thm domainMatch_sub
theorem domainMatch_sub (sub dom : List Char) : domainMatch (sub ++ '.' :: dom) dom = true
--@thm sameKey_refl
theorem sameKey_refl (c : Ck) : sameKey c c = true
--@thm sameKey_comm
theorem sameKey_comm (a b : Ck) : sameKey a b = sameKey b a
--@thm store_mem
theorem store_mem (now : Nat) (jar : List Ck) (c : Ck) (h : now < c.expires) : c ∈ store now jar c
--@thm store_expired
theorem store_expired (now : Nat) (jar : List Ck) (c : Ck) (h : c.expires ≤ now) : ∀ d ∈ store now jar c, sameKey d c = false
--@thm store_unique
theorem store_unique (now : Nat) (jar : List Ck) (c d : Ck) (hd : d ∈ store now jar c) (hk : sameKey d c = true) : d = c
--@thm store_nodup
theorem store_nodup (now : Nat) (jar : List Ck) (c : Ck) (h : NoDup jar) : NoDup (store now jar c)
--@thm store_length
theorem store_length (now : Nat) (jar : List Ck) (c : Ck) (h : NoDup jar) : (store now jar c).length ≤ jar.length + 1
--@thm store_idem
theorem store_idem (now : Nat) (jar : List Ck) (c : Ck) : store now (store now jar c) c = store now jar c
--@thm store_other
theorem store_other (now : Nat) (jar : List Ck) (c d : Ck) (hd : d ∈ jar) (hk : sameKey d c = false) : d ∈ store now jar c
--@thm forRequest_live
theorem forRequest_live (now : Nat) (jar : List Ck) (host path : List Char) : ∀ d ∈ forRequest now jar host path, now < d.expires
--@thm forRequest_evict
theorem forRequest_evict (now : Nat) (jar : List Ck) (host path : List Char) :
    forRequest now (evict now jar) host path = forRequest now jar host path
--@thm evict_idem
theorem evict_idem (now : Nat) (jar : List Ck) : evict now (evict now jar) = evict now jar
--@thm forRequest_sublist
theorem forRequest_sublist (now : Nat) (jar : List Ck) (host path : List Char) : (forRequest now jar host path).Sublist jar
--@test
#guard domainMatch "www.example.com".toList "example.com".toList = true
#guard domainMatch "badexample.com".toList "example.com".toList = false
#guard pathMatch "/docs/a".toList "/docs".toList = true
#guard pathMatch "/docsx".toList "/docs".toList = false
#guard pathMatch "/docs/".toList "/docs/".toList = true
#guard (store 5 (store 5 [] ⟨['a'], ['1'], ['h'], ['/'], 9⟩) ⟨['a'], ['2'], ['h'], ['/'], 9⟩).map (·.value) = [['2']]
#guard (store 5 [⟨['a'], ['1'], ['h'], ['/'], 9⟩] ⟨['a'], ['2'], ['h'], ['/'], 3⟩) = []
