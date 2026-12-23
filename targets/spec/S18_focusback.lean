--@ns VP.FocusBack
--@component L-FOCUS-BACK | ladder alternative: focus restoration on Back/Forward (history entries carry the focused control)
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

--@thm back_fwd
theorem back_fwd (h : Hist) (hb : h.back ≠ []) : goFwd (goBack h) = h
--@thm fwd_back
theorem fwd_back (h : Hist) (hf : h.fwd ≠ []) : goBack (goFwd h) = h
--@thm back_size
theorem back_size (h : Hist) : size (goBack h) = size h ∧ size (goFwd h) = size h
--@thm visit_size
theorem visit_size (h : Hist) (p : Nat) : size (visit h p) = h.back.length + 2
--@thm visit_clears_fwd
theorem visit_clears_fwd (h : Hist) (p : Nat) : goFwd (visit h p) = visit h p
--@thm back_after_visit_save
theorem back_after_visit_save (h : Hist) (s : Nat) (f : Option Nat) (p : Nat) :
    (goBack (visit (save h s f) p)).cur = ⟨h.cur.page, s, f⟩
--@thm restore_lt
theorem restore_lt (e : Entry) (n i : Nat) (h : restore e n = some i) : i < n
--@thm restore_saved
theorem restore_saved (h : Hist) (s n i : Nat) (p : Nat) (hi : i < n) :
    restore (goBack (visit (save h s (some i)) p)).cur n = some i
--@thm restore_shrunk
theorem restore_shrunk (e : Entry) (n i : Nat) (hf : e.focus = some i) (hn : n ≤ i) : restore e n = none
--@thm save_page
theorem save_page (h : Hist) (s : Nat) (f : Option Nat) : (save h s f).cur.page = h.cur.page ∧ (save h s f).back = h.back
--@thm forward_keeps_focus
theorem forward_keeps_focus (h : Hist) (s : Nat) (f : Option Nat) (hb : h.back ≠ []) :
    (goFwd (save (goBack (save h s f)) 0 none)).cur = ⟨h.cur.page, s, f⟩
--@test
def h0 : Hist := ⟨[], ⟨1, 0, none⟩, []⟩
#guard (goBack (visit (save h0 40 (some 2)) 7)).cur = ⟨1, 40, some 2⟩
#guard restore (goBack (visit (save h0 40 (some 2)) 7)).cur 3 = some 2
#guard restore (goBack (visit (save h0 40 (some 2)) 7)).cur 2 = none
#guard goFwd (goBack (visit h0 7)) = visit h0 7
