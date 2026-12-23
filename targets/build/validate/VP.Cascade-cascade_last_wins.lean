namespace VP.Cascade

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


theorem cascade_last_wins (e : El) (path : List El) (rs : List Rule) (r : Rule)
    (hm : selMatch e path r.subj r.anc = true)
    (hs : ∀ q ∈ rs, selMatch e path q.subj q.anc = true → spec q.subj q.anc ≤ spec r.subj r.anc) :
    cascade e path (rs ++ [r]) = some r.value :=
  by sorry

end VP.Cascade
