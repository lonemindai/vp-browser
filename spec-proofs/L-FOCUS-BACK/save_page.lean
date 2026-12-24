namespace VP.FocusBack

structure Entry where
  page : Nat
  scroll : Nat
  focus : Option Nat
  deriving DecidableEq, Repr

structure Hist where
  back : List Entry
  cur : Entry
  fwd : List Entry
  deriving DecidableEq, Repr

/-- Save the live scroll and focus into the current entry. -/
def save (h : Hist) (scroll : Nat) (focus : Option Nat) : Hist := { h with cur := { h.cur with scroll := scroll, focus := focus } }

def visit (h : Hist) (p : Nat) : Hist := ⟨h.cur :: h.back, ⟨p, 0, none⟩, []⟩

def goBack (h : Hist) : Hist :=
  match h.back with
  | e :: es => ⟨es, e, h.cur :: h.fwd⟩
  | [] => h

def goFwd (h : Hist) : Hist :=
  match h.fwd with
  | e :: es => ⟨h.cur :: h.back, e, es⟩
  | [] => h

/-- Restore focus on the shown page if the saved index is still a focusable control (`n` focusables). -/
def restore (e : Entry) (n : Nat) : Option Nat :=
  match e.focus with
  | some i => if i < n then some i else none
  | none => none

def size (h : Hist) : Nat := h.back.length + 1 + h.fwd.length


theorem save_page (h : Hist) (s : Nat) (f : Option Nat) : (save h s f).cur.page = h.cur.page ∧ (save h s f).back = h.back :=
 by
  simp [save, VP.FocusBack.Hist]
  <;> rfl

end VP.FocusBack
