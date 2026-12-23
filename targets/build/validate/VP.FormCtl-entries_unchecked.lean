namespace VP.FormCtl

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


theorem entries_unchecked (cs : List Ctl) (i : Nat) (c : Ctl) (hc : cs[i]? = some c) (hk : c.kind = .checkbox)
    (hu : c.checked = false) : (entries (toggle cs i) none).length = (entries cs none).length + (if c.disabled || c.name.isEmpty then 0 else 1) :=
  by sorry

end VP.FormCtl
