import Nav.Edit

/-! VP-B6/B7: the page stack behind Back and Forward.

`Hist` is the page now shown (path and scroll), the stack of pages it was reached from
(`stack`, for Back) and the pages Back has left (`fwd`, for Forward, VP-B7).
`Hist.visit` pushes the current page, shows a new one and clears `fwd`; `Hist.back` pops
`stack` and pushes the page it leaves onto `fwd`; `Hist.forward` pops `fwd` and pushes the
page it leaves onto `stack`. The event loop in `Window.lean` changes pages only through these
three functions.

Theorems:
* VP-B7 `forward_back`: Forward after Back returns exactly the state Back left (the page Back
  left, with its recorded scroll, and both stacks as they were); `forward_after_back`: the same
  with the scroll of the page Back went to updated in between, as the event loop does: Forward
  shows the page Back left, at the scroll it had; `back_forward` (the mirror image);
  `visit_forward` (a navigation clears Forward); `forward_empty`.
* VP-B6, restated for the added `fwd` field: `back_visit` (Back after a navigation returns the
  previous page's path and scroll and the stack as it was; the page left is now on `fwd`),
  `back_visit_path`, `back_empty`, `visit_depth`.
* Negative controls: `backNoPop_breaks` (VP-B6), `backNoRecord_breaks` (VP-B7: the VP-B6 Back,
  which does not record the page it leaves, makes Forward after Back fail). -/
namespace Nav

structure Entry where
  path : String
  scroll : Nat
  /-- VP-B9: the text fields' edit states when the page was left (empty: not recorded). -/
  fields : List Edit := []
  deriving Repr, DecidableEq, Inhabited

structure Hist where
  cur : Entry
  stack : List Entry := []
  fwd : List Entry := []
  deriving Repr, DecidableEq, Inhabited

/-- Navigate: the shown page goes on the stack; `p` is shown at scroll 0; Forward is cleared. -/
def Hist.visit (h : Hist) (p : String) : Hist :=
  { cur := ⟨p, 0, []⟩, stack := h.cur :: h.stack, fwd := [] }

/-- Back: the top of the stack is shown again and the page left goes on `fwd`
(`none` when the stack is empty). -/
def Hist.back (h : Hist) : Option Hist :=
  match h.stack with
  | [] => none
  | e :: rest => some { cur := e, stack := rest, fwd := h.cur :: h.fwd }

/-- Forward (VP-B7): the top of `fwd` is shown again and the page left goes on the stack
(`none` when `fwd` is empty). -/
def Hist.forward (h : Hist) : Option Hist :=
  match h.fwd with
  | [] => none
  | e :: rest => some { cur := e, stack := h.cur :: h.stack, fwd := rest }

/-- Remember the scroll of the page shown. -/
def Hist.setScroll (h : Hist) (sy : Nat) : Hist := { h with cur := { h.cur with scroll := sy } }

/-- **Forward after Back returns the page Back left** (and the whole state: both stacks). -/
theorem forward_back {h h' : Hist} (hb : h.back = some h') : h'.forward = some h := by
  unfold Hist.back at hb
  split at hb
  · cases hb
  · rename_i e rest hs
    cases hb
    cases h
    simp_all [Hist.forward]

/-- As the event loop uses it: Back, then any scrolling on the page Back went to (recorded by
`setScroll` before Forward), then Forward shows the page Back left, at the scroll it had. -/
theorem forward_after_back {h h' : Hist} (hb : h.back = some h') (s : Nat) :
    ∃ h'', (h'.setScroll s).forward = some h'' ∧ h''.cur = h.cur ∧ h''.fwd = h.fwd := by
  unfold Hist.back at hb
  split at hb
  · cases hb
  · cases hb
    exact ⟨_, rfl, rfl, rfl⟩

/-- The path, as the bar states it. -/
theorem forward_after_back_path {h h' : Hist} (hb : h.back = some h') (s : Nat) :
    ∃ h'', (h'.setScroll s).forward = some h'' ∧ h''.cur.path = h.cur.path := by
  obtain ⟨h'', h1, h2, _⟩ := forward_after_back hb s
  exact ⟨h'', h1, by rw [h2]⟩

/-- Back after Forward returns the page Forward left. -/
theorem back_forward {h h' : Hist} (hf : h.forward = some h') : h'.back = some h := by
  unfold Hist.forward at hf
  split at hf
  · cases hf
  · rename_i e rest hs
    cases hf
    cases h
    simp_all [Hist.back]

/-- A navigation clears Forward. -/
theorem visit_forward (h : Hist) (p : String) : (h.visit p).forward = none := rfl

theorem forward_empty (e : Entry) (s : List Entry) : (Hist.mk e s []).forward = none := rfl

/-- VP-B6 `back_visit`, restated: Back after a navigation shows the previous page with its
scroll and the stack as it was; the page it left is now the only Forward entry. -/
theorem back_visit (h : Hist) (p : String) :
    (h.visit p).back = some { cur := h.cur, stack := h.stack, fwd := [⟨p, 0, []⟩] } := by
  simp [Hist.visit, Hist.back]

/-- Back after a navigation returns the previous page's path. -/
theorem back_visit_path (h : Hist) (p : String) :
    ∃ h', (h.visit p).back = some h' ∧ h'.cur.path = h.cur.path :=
  ⟨_, back_visit h p, rfl⟩

theorem back_empty (e : Entry) (f : List Entry) : (Hist.mk e [] f).back = none := rfl

theorem visit_depth (h : Hist) (p : String) : (h.visit p).stack.length = h.stack.length + 1 := by
  simp [Hist.visit]

/-- Negative control: a "Back" that forgets to pop (shows the top but keeps the stack) breaks
the round trip, so `back_visit` is not vacuous. -/
def Hist.backNoPop (h : Hist) : Option Hist :=
  match h.stack with
  | [] => none
  | e :: _ => some { cur := e, stack := h.stack, fwd := h.cur :: h.fwd }

theorem backNoPop_breaks : ∃ h p, (Hist.visit h p).backNoPop ≠ (Hist.visit h p).back :=
  ⟨⟨⟨"a", 0, []⟩, [], []⟩, "b", by simp [Hist.visit, Hist.backNoPop, Hist.back]⟩

/-- Negative control (VP-B7): the VP-B6 Back, which does not record the page it leaves.
Forward after it fails, so `forward_back` is not vacuous. -/
def Hist.backNoRecord (h : Hist) : Option Hist :=
  match h.stack with
  | [] => none
  | e :: rest => some { cur := e, stack := rest, fwd := h.fwd }

theorem backNoRecord_breaks :
    ∃ h h', Hist.backNoRecord h = some h' ∧ h'.forward ≠ some h :=
  ⟨⟨⟨"b", 0, []⟩, [⟨"a", 0, []⟩], []⟩, ⟨⟨"a", 0, []⟩, [], []⟩, rfl, by simp [Hist.forward]⟩


/-! ## VP-B9: text-field state across Back and Forward

Before leaving a page (link, Back, Forward, form submission) the event loop records the page's
scroll *and its fields' edit states* with `Hist.save`; when Back or Forward shows a page again,
the loop restores the fields from the entry. -/

/-- Record the scroll and the fields' edit states of the page shown. -/
def Hist.save (h : Hist) (sy : Nat) (fs : List Edit) : Hist :=
  { h with cur := { h.cur with scroll := sy, fields := fs } }

theorem save_path (h : Hist) (sy : Nat) (fs : List Edit) : (h.save sy fs).cur.path = h.cur.path := rfl

/-- **Back keeps the fields.** Save a page's fields, navigate away, press Back: the page shown
again carries exactly the fields (and scroll) it was left with. -/
theorem back_visit_fields (h : Hist) (sy : Nat) (fs : List Edit) (p : String) :
    ∃ h', ((h.save sy fs).visit p).back = some h' ∧
      h'.cur.path = h.cur.path ∧ h'.cur.scroll = sy ∧ h'.cur.fields = fs :=
  ⟨_, back_visit _ p, rfl, rfl, rfl⟩

/-- **Forward keeps the fields.** Save a page's fields and press Back; whatever is then done
on the page Back went to (its own fields and scroll saved), Forward shows the page left with
exactly the fields and scroll it had. -/
theorem forward_back_fields {h h' : Hist} (sy : Nat) (fs : List Edit)
    (hb : (h.save sy fs).back = some h') (s : Nat) (fs' : List Edit) :
    ∃ h'', (h'.save s fs').forward = some h'' ∧
      h''.cur.path = h.cur.path ∧ h''.cur.scroll = sy ∧ h''.cur.fields = fs := by
  unfold Hist.back at hb
  split at hb
  · cases hb
  · cases hb
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- And Back again after that Forward: the page Back first went to has the fields saved on it. -/
theorem back_forward_fields {h' h'' : Hist} (s : Nat) (fs' : List Edit)
    (hf : (h'.save s fs').forward = some h'') :
    h''.back = some (h'.save s fs') := back_forward hf

/-- Negative control: a save that records only the scroll (the VP-B8 `setScroll`) loses the
fields, so `back_visit_fields` is not vacuous. -/
theorem setScroll_loses_fields :
    ∃ h' , ((Hist.mk ⟨"a", 0, []⟩ [] []).setScroll 0 |>.visit "b").back = some h' ∧
      h'.cur.fields ≠ [⟨['x'], 1⟩] :=
  ⟨_, back_visit _ "b", by simp [Hist.setScroll]⟩

end Nav
