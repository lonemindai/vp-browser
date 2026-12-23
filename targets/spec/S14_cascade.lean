--@ns VP.Cascade
--@component L-CSS-CASCADE | browser engine: CSS selector matching (type/class/id/descendant), specificity, cascade order
structure El where
  tag : List Char
  id : Option (List Char)
  classes : List (List Char)
  deriving DecidableEq, Repr

inductive Simple where
  | tag (t : List Char)
  | cls (c : List Char)
  | id (i : List Char)
  | univ
  deriving DecidableEq, Repr

def matchSimple (e : El) : Simple → Bool
  | .tag t => e.tag == t
  | .cls c => e.classes.contains c
  | .id i => e.id == some i
  | .univ => true

/-- A compound selector (all must match) and a descendant chain: `sel` = ancestors' compounds, then the subject. -/
def matchCompound (e : El) (c : List Simple) : Bool := c.all (matchSimple e)

/-- `path` is the element's ancestors, nearest first. Descendant combinator, greedy nearest-ancestor match. -/
def matchDesc : List (List Simple) → List El → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, a :: as => if matchCompound a c then matchDesc cs as else matchDesc (c :: cs) as

def selMatch (e : El) (path : List El) (subj : List Simple) (anc : List (List Simple)) : Bool :=
  matchCompound e subj && matchDesc anc path

/-- Specificity (ids, classes, types) as a Nat triple encoded lexicographically (< 1000 of each). -/
def specOne : Simple → Nat
  | .id _ => 1000000
  | .cls _ => 1000
  | .tag _ => 1
  | .univ => 0

def spec (subj : List Simple) (anc : List (List Simple)) : Nat :=
  (subj.map specOne).sum + ((anc.map (fun c => (c.map specOne).sum)).sum)

structure Rule where
  subj : List Simple
  anc : List (List Simple)
  value : Nat
  deriving DecidableEq, Repr

/-- Cascade: among matching rules, highest specificity wins; on ties the later rule wins. -/
def cascade (e : El) (path : List El) (rs : List Rule) : Option Nat :=
  (rs.foldl (fun best r =>
    if selMatch e path r.subj r.anc then
      match best with
      | some (s, _) => if s ≤ spec r.subj r.anc then some (spec r.subj r.anc, r.value) else best
      | none => some (spec r.subj r.anc, r.value)
    else best) none).map (·.2)

--@thm matchCompound_nil
theorem matchCompound_nil (e : El) : matchCompound e [] = true
--@thm matchCompound_append
theorem matchCompound_append (e : El) (a b : List Simple) :
    matchCompound e (a ++ b) = (matchCompound e a && matchCompound e b)
--@thm matchDesc_nil
theorem matchDesc_nil (path : List El) : matchDesc [] path = true
--@thm matchDesc_skip
theorem matchDesc_skip (cs : List (List Simple)) (a : El) (path : List El) (h : matchDesc cs path = true) :
    matchDesc cs (a :: path) = true
--@thm matchDesc_append_path
theorem matchDesc_append_path (cs : List (List Simple)) (p q : List El) (h : matchDesc cs p = true) :
    matchDesc cs (p ++ q) = true
--@thm matchDesc_length
theorem matchDesc_length (cs : List (List Simple)) (p : List El) (h : matchDesc cs p = true) : cs.length ≤ p.length
--@thm spec_append
theorem spec_append (a b : List Simple) : spec (a ++ b) [] = spec a [] + spec b []
--@thm spec_univ
theorem spec_univ (n : Nat) : spec (List.replicate n .univ) [] = 0
--@thm cascade_nil
theorem cascade_nil (e : El) (path : List El) : cascade e path [] = none
--@thm cascade_none
theorem cascade_none (e : El) (path : List El) (rs : List Rule)
    (h : ∀ r ∈ rs, selMatch e path r.subj r.anc = false) : cascade e path rs = none
--@thm cascade_some
theorem cascade_some (e : El) (path : List El) (rs : List Rule) (r : Rule) (hr : r ∈ rs)
    (hm : selMatch e path r.subj r.anc = true) : (cascade e path rs).isSome = true
--@thm cascade_from_matching
theorem cascade_from_matching (e : El) (path : List El) (rs : List Rule) (v : Nat) (h : cascade e path rs = some v) :
    ∃ r ∈ rs, selMatch e path r.subj r.anc = true ∧ r.value = v
--@thm cascade_last_wins
theorem cascade_last_wins (e : El) (path : List El) (rs : List Rule) (r : Rule)
    (hm : selMatch e path r.subj r.anc = true)
    (hs : ∀ q ∈ rs, selMatch e path q.subj q.anc = true → spec q.subj q.anc ≤ spec r.subj r.anc) :
    cascade e path (rs ++ [r]) = some r.value
--@test
def d : El := ⟨"div".toList, some "main".toList, ["a".toList]⟩
def p : El := ⟨"p".toList, none, ["b".toList, "c".toList]⟩
#guard selMatch p [d] [.cls "b".toList] [[.tag "div".toList]] = true
#guard selMatch p [d] [.cls "b".toList] [[.tag "span".toList]] = false
#guard cascade p [d] [⟨[.tag "p".toList], [], 1⟩, ⟨[.cls "b".toList], [], 2⟩, ⟨[.tag "p".toList], [], 3⟩] = some 2
#guard cascade p [d] [⟨[.cls "c".toList], [], 1⟩, ⟨[.cls "b".toList], [], 2⟩] = some 2
#guard cascade p [d] [⟨[.cls "b".toList], [[.id "main".toList]], 5⟩, ⟨[.cls "b".toList, .cls "c".toList], [], 6⟩] = some 5
