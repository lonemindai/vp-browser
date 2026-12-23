--@ns VP.FormCtl
--@component L-B10-CONTROLS | ladder VP-B10: checkbox, radio groups, submit buttons, WHATWG form entry list
inductive Kind where
  | text
  | checkbox
  | radio
  | submit
  deriving DecidableEq, Repr

structure Ctl where
  kind : Kind
  name : List Char
  value : List Char
  checked : Bool
  disabled : Bool
  deriving DecidableEq, Repr

/-- Toggle a checkbox at index i (Space or click); other controls unchanged. -/
def toggle (cs : List Ctl) (i : Nat) : List Ctl :=
  cs.mapIdx (fun j c => if j = i && c.kind == .checkbox && !c.disabled then { c with checked := !c.checked } else c)

/-- Select radio i: it becomes checked, every other radio of the same name is unchecked. -/
def pick (cs : List Ctl) (i : Nat) : List Ctl :=
  match cs[i]? with
  | some r =>
    if r.kind == .radio && !r.disabled then
      cs.mapIdx (fun j c => if c.kind == .radio && c.name == r.name then { c with checked := j == i } else c)
    else cs
  | none => cs

/-- Does a control contribute to the entry list (WHATWG "constructing the entry list", the cases covered here)?
    `sub` is the index of the submitter button, if any. -/
def sends (sub : Option Nat) (j : Nat) (c : Ctl) : Bool :=
  !c.disabled && !c.name.isEmpty &&
  match c.kind with
  | .text => true
  | .checkbox => c.checked
  | .radio => c.checked
  | .submit => sub == some j

def entries (cs : List Ctl) (sub : Option Nat) : List (List Char × List Char) :=
  ((cs.zipIdx).filter (fun p => sends sub p.2 p.1)).map (fun p => (p.1.name, p.1.value))

/-- Radios of a group checked. -/
def checkedIn (cs : List Ctl) (n : List Char) : Nat :=
  (cs.filter (fun c => c.kind == .radio && c.name == n && c.checked)).length

--@thm toggle_length
theorem toggle_length (cs : List Ctl) (i : Nat) : (toggle cs i).length = cs.length
--@thm toggle_toggle
theorem toggle_toggle (cs : List Ctl) (i : Nat) : toggle (toggle cs i) i = cs
--@thm toggle_other
theorem toggle_other (cs : List Ctl) (i j : Nat) (h : j ≠ i) : (toggle cs i)[j]? = cs[j]?
--@thm pick_length
theorem pick_length (cs : List Ctl) (i : Nat) : (pick cs i).length = cs.length
--@thm pick_checked
theorem pick_checked (cs : List Ctl) (i : Nat) (r : Ctl) (hr : cs[i]? = some r) (hk : r.kind = .radio)
    (hd : r.disabled = false) : ((pick cs i)[i]?).map (·.checked) = some true
--@thm pick_exclusive
theorem pick_exclusive (cs : List Ctl) (i : Nat) (r : Ctl) (hr : cs[i]? = some r) (hk : r.kind = .radio)
    (hd : r.disabled = false) : checkedIn (pick cs i) r.name = 1
--@thm pick_idem
theorem pick_idem (cs : List Ctl) (i : Nat) : pick (pick cs i) i = pick cs i
--@thm pick_other_group
theorem pick_other_group (cs : List Ctl) (i : Nat) (r : Ctl) (n : List Char) (hr : cs[i]? = some r) (hn : n ≠ r.name) :
    checkedIn (pick cs i) n = checkedIn cs n
--@thm entries_length
theorem entries_length (cs : List Ctl) (sub : Option Nat) : (entries cs sub).length ≤ cs.length
--@thm entries_disabled
theorem entries_disabled (cs : List Ctl) (sub : Option Nat) (h : ∀ c ∈ cs, c.disabled = true) : entries cs sub = []
--@thm entries_append
theorem entries_append (a b : List Ctl) :
    entries (a ++ b) none = entries a none ++ entries b none
--@thm entries_text
theorem entries_text (n v : List Char) (hn : n ≠ []) :
    entries [⟨.text, n, v, false, false⟩] none = [(n, v)]
--@thm entries_unchecked
theorem entries_unchecked (cs : List Ctl) (i : Nat) (c : Ctl) (hc : cs[i]? = some c) (hk : c.kind = .checkbox)
    (hu : c.checked = false) : (entries (toggle cs i) none).length = (entries cs none).length + (if c.disabled || c.name.isEmpty then 0 else 1)
--@test
def tc : List Ctl := [⟨.text, ['q'], ['x'], false, false⟩, ⟨.checkbox, ['c'], ['1'], false, false⟩,
  ⟨.radio, ['r'], ['a'], true, false⟩, ⟨.radio, ['r'], ['b'], false, false⟩, ⟨.submit, ['s'], "go".toList, false, false⟩]
#guard entries tc none = [(['q'], ['x']), (['r'], ['a'])]
#guard entries tc (some 4) = [(['q'], ['x']), (['r'], ['a']), (['s'], "go".toList)]
#guard entries (pick (toggle tc 1) 3) none = [(['q'], ['x']), (['c'], ['1']), (['r'], ['b'])]
#guard checkedIn (pick tc 3) ['r'] = 1
#guard toggle (toggle tc 1) 1 = tc
#guard (List.range 5).all (fun i => pick (pick tc i) i == pick tc i)
#guard (entries (toggle tc 1) none).length = (entries tc none).length + 1
