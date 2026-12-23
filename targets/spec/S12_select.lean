--@ns VP.Select
--@component L-SELECT-CLIP | ladder alternative: text selection (Shift+arrows, Shift+Home/End), copy, cut, paste
structure Ed where
  buf : List Char
  anchor : Nat
  focus : Nat
  deriving DecidableEq, Repr

def WF (e : Ed) : Prop := e.anchor ≤ e.buf.length ∧ e.focus ≤ e.buf.length

def lo (e : Ed) : Nat := min e.anchor e.focus
def hi (e : Ed) : Nat := max e.anchor e.focus

def selected (e : Ed) : List Char := (e.buf.drop (lo e)).take (hi e - lo e)
def collapsed (e : Ed) : Bool := e.anchor == e.focus

def extendLeft (e : Ed) : Ed := { e with focus := e.focus - 1 }
def extendRight (e : Ed) : Ed := { e with focus := min (e.focus + 1) e.buf.length }
def extendHome (e : Ed) : Ed := { e with focus := 0 }
def extendEnd (e : Ed) : Ed := { e with focus := e.buf.length }
def selectAll (e : Ed) : Ed := ⟨e.buf, 0, e.buf.length⟩

/-- Replace the selection with `s`; the caret lands after the inserted text. -/
def paste (s : List Char) (e : Ed) : Ed :=
  let k := lo e + s.length
  ⟨e.buf.take (lo e) ++ s ++ e.buf.drop (hi e), k, k⟩

/-- Cut: the clipboard gets the selection, the buffer loses it. -/
def cut (e : Ed) : List Char × Ed := (selected e, paste [] e)

--@thm lo_le_hi
theorem lo_le_hi (e : Ed) : lo e ≤ hi e
--@thm extend_wf
theorem extend_wf (e : Ed) (h : WF e) : WF (extendLeft e) ∧ WF (extendRight e) ∧ WF (extendHome e) ∧ WF (extendEnd e)
--@thm selected_length
theorem selected_length (e : Ed) (h : WF e) : (selected e).length = hi e - lo e
--@thm collapsed_selected
theorem collapsed_selected (e : Ed) (h : collapsed e = true) : selected e = []
--@thm selectAll_selected
theorem selectAll_selected (e : Ed) : selected (selectAll e) = e.buf
--@thm paste_wf
theorem paste_wf (s : List Char) (e : Ed) (h : WF e) : WF (paste s e)
--@thm paste_length
theorem paste_length (s : List Char) (e : Ed) (h : WF e) :
    (paste s e).buf.length = e.buf.length - (hi e - lo e) + s.length
--@thm paste_collapsed
theorem paste_collapsed (s : List Char) (e : Ed) : collapsed (paste s e) = true
--@thm cut_paste
theorem cut_paste (e : Ed) (h : WF e) : (paste (cut e).1 (cut e).2).buf = e.buf
--@thm paste_selectAll
theorem paste_selectAll (s : List Char) (e : Ed) : (paste s (selectAll e)).buf = s
--@thm extendRight_left
theorem extendRight_left (e : Ed) (h : WF e) (hf : 0 < e.focus) : extendRight (extendLeft e) = e
--@thm selected_sublist
theorem selected_sublist (e : Ed) : (selected e).Sublist e.buf
--@thm extendEnd_selected
theorem extendEnd_selected (e : Ed) (h : WF e) : selected (extendEnd e) = e.buf.drop e.anchor
--@test
#guard selected ⟨"hello".toList, 4, 1⟩ = "ell".toList
#guard (paste "XY".toList ⟨"hello".toList, 1, 4⟩).buf = "hXYo".toList
#guard (cut ⟨"hello".toList, 1, 4⟩).1 = "ell".toList
#guard (List.range 6).all (fun a => (List.range 6).all (fun f => let e : Ed := ⟨"hello".toList, a, f⟩; (paste (cut e).1 (cut e).2).buf == e.buf))
#guard (List.range 6).all (fun a => (List.range 6).all (fun f => let e : Ed := ⟨"hello".toList, a, f⟩; (paste "ab".toList e).buf.length == 5 - (hi e - lo e) + 2))
