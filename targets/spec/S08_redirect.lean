--@ns VP.Redirect
--@component S-HTTP-REDIRECT | substrate/HTTP: redirect following with hop limit, method rewriting, loop detection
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

--@thm nextMethod_get
theorem nextMethod_get (s : Nat) : nextMethod .get s = .get
--@thm nextMethod_head
theorem nextMethod_head (s : Nat) : nextMethod .head s = .head
--@thm nextMethod_307
theorem nextMethod_307 (m : Method) : nextMethod m 307 = m ∧ nextMethod m 308 = m
--@thm nextMethod_idem
theorem nextMethod_idem (m : Method) (s : Nat) : nextMethod (nextMethod m s) s = nextMethod m s
--@thm follow_final_not_redirect
theorem follow_final_not_redirect (srv : Nat → Method → Resp) (fuel p : Nat) (m : Method) (h0 : Nat)
    (q : Nat) (r : Resp) (m' : Method) (h : Nat) (hf : follow srv fuel p m h0 = some (q, r, m', h)) :
    isRedirect r.status = false
--@thm follow_hops
theorem follow_hops (srv : Nat → Method → Resp) (fuel p : Nat) (m : Method) (h0 : Nat)
    (q : Nat) (r : Resp) (m' : Method) (h : Nat) (hf : follow srv fuel p m h0 = some (q, r, m', h)) :
    h0 ≤ h ∧ h ≤ h0 + fuel
--@thm follow_response
theorem follow_response (srv : Nat → Method → Resp) (fuel p : Nat) (m : Method) (h0 : Nat)
    (q : Nat) (r : Resp) (m' : Method) (h : Nat) (hf : follow srv fuel p m h0 = some (q, r, m', h)) :
    srv q m' = r
--@thm follow_no_redirect
theorem follow_no_redirect (srv : Nat → Method → Resp) (fuel p : Nat) (m : Method) (h0 : Nat)
    (hr : isRedirect (srv p m).status = false) : follow srv fuel p m h0 = some (p, srv p m, m, h0)
--@thm follow_get_stays_get
theorem follow_get_stays_get (srv : Nat → Method → Resp) (fuel p : Nat) (h0 : Nat)
    (q : Nat) (r : Resp) (m' : Method) (h : Nat) (hf : follow srv fuel p .get h0 = some (q, r, m', h)) :
    m' = .get
--@thm follow_loop_fails
theorem follow_loop_fails (srv : Nat → Method → Resp) (fuel p : Nat) (h0 : Nat)
    (hl : ∀ m, srv p m = ⟨302, some p⟩) : follow srv fuel p .get h0 = none
--@test
#guard nextMethod .post 302 = .get
#guard nextMethod .post 307 = .post
#guard nextMethod .head 303 = .head
#guard (follow (fun p _ => if p < 3 then ⟨301, some (p + 1)⟩ else ⟨200, none⟩) 5 0 .post 0).map (fun x => (x.1, x.2.2.1, x.2.2.2)) = some (3, .get, 3)
#guard (follow (fun p _ => if p < 3 then ⟨301, some (p + 1)⟩ else ⟨200, none⟩) 2 0 .get 0) = none
#guard [Method.get, .head, .post].all (fun m => [300, 301, 302, 303, 307, 308, 200].all (fun s => nextMethod (nextMethod m s) s == nextMethod m s))
