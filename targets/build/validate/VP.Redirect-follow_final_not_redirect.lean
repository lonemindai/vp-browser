namespace VP.Redirect

inductive Method where
  | get
  | head
  | post
  deriving DecidableEq, Repr

structure Resp where
  status : Nat
  location : Option Nat   -- target page id
  deriving DecidableEq, Repr

def isRedirect (s : Nat) : Bool := s == 301 || s == 302 || s == 303 || s == 307 || s == 308

/-- Fetch fetch rewriting (WHATWG fetch §4.4 step 12): 303 turns non-HEAD into GET; 301/302 turn POST into GET. -/
def nextMethod (m : Method) (s : Nat) : Method :=
  if s == 303 && m != .head then .get
  else if (s == 301 || s == 302) && m == .post then .get
  else m

/-- Follow redirects from page `p` through `server`, at most `limit` hops.
    Returns the final page, response, method and hop count; `none` when the limit is exceeded or a Location is missing. -/
def follow (server : Nat → Method → Resp) : Nat → Nat → Method → Nat → Option (Nat × Resp × Method × Nat)
  | 0, p, m, hops => let r := server p m; if isRedirect r.status then none else some (p, r, m, hops)
  | fuel + 1, p, m, hops =>
    let r := server p m
    if isRedirect r.status then
      match r.location with
      | some q => follow server fuel q (nextMethod m r.status) (hops + 1)
      | none => none
    else some (p, r, m, hops)


theorem follow_final_not_redirect (srv : Nat → Method → Resp) (fuel p : Nat) (m : Method) (h0 : Nat)
    (q : Nat) (r : Resp) (m' : Method) (h : Nat) (hf : follow srv fuel p m h0 = some (q, r, m', h)) :
    isRedirect r.status = false :=
  by sorry

end VP.Redirect
