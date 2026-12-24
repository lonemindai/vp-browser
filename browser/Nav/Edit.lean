/-! VP-B8: the edit buffer of a single-line text field.

The buffer is a list of characters and the caret an index into it: the caret sits before
`buf[caret]`, and `caret = buf.length` puts it after the last character. `WF` (well formed)
says the caret is inside the buffer. The event loop changes a field only through the four
operations below:

* `ins c`: a typed character goes in at the caret, and the caret moves past it;
* `bksp`: Backspace deletes the character before the caret (nothing at the start);
* `left`, `right`: the arrow keys move the caret by one, stopping at the ends.

A text event can carry several characters; `insStr` inserts them one by one.

Theorems:
* `bksp_ins` (**the edit theorem**): on a well-formed buffer, insert-then-delete at the caret
  restores the buffer and the caret exactly: `(e.ins c).bksp = e`.
* `bkspN_insStr`: typing a string and then pressing Backspace once per character restores the
  buffer and the caret.
* `ins_bksp`: the other direction: Backspace, then typing the deleted character again,
  restores the buffer and the caret.
* `ins_buf`, `ins_caret`: where `ins` puts the character (between `take caret` and
  `drop caret`) and that the caret moves past it.
* `ins_wf`, `bksp_wf`, `left_wf`, `right_wf`, `insStr_wf`: every operation keeps the caret
  inside the buffer, so the theorems above apply at every step of the event loop.
* `bksp_start`: Backspace at the start of the buffer changes nothing.
* `ins_length`, `bksp_length`: insert adds one character, Backspace (not at the start) removes
  one.
* `bkspNoMove_breaks`: negative control: a Backspace that deletes but does not move the caret
  back does not restore the caret. -/
namespace Nav

structure Edit where
  buf : List Char
  caret : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Edit

/-- The caret is inside the buffer. -/
def WF (e : Edit) : Prop := e.caret ≤ e.buf.length

/-- A field holding `s` with the caret after its last character (an `<input value=…>`). -/
def ofString (s : String) : Edit := ⟨s.toList, s.length⟩

/-- Insert `c` at the caret; the caret moves past it. -/
def ins (c : Char) (e : Edit) : Edit :=
  ⟨e.buf.take e.caret ++ c :: e.buf.drop e.caret, e.caret + 1⟩

/-- Backspace: delete the character before the caret and move the caret back onto its place;
at the start of the buffer nothing happens. -/
def bksp (e : Edit) : Edit :=
  if e.caret = 0 then e else ⟨e.buf.take (e.caret - 1) ++ e.buf.drop e.caret, e.caret - 1⟩

/-- Left arrow: caret back by one, stopping at the start. -/
def left (e : Edit) : Edit := ⟨e.buf, e.caret - 1⟩

/-- Right arrow: caret forward by one, stopping at the end. -/
def right (e : Edit) : Edit := ⟨e.buf, min (e.caret + 1) e.buf.length⟩

/-- A text event: its characters inserted one after another. -/
def insStr : List Char → Edit → Edit
  | [], e => e
  | c :: cs, e => insStr cs (e.ins c)

/-- `n` Backspaces. -/
def bkspN : Nat → Edit → Edit
  | 0, e => e
  | n + 1, e => bkspN n e.bksp

theorem ofString_wf (s : String) : (ofString s).WF := by
  simp [ofString, WF, String.length_toList]

theorem ins_buf (c : Char) (e : Edit) : (e.ins c).buf = e.buf.take e.caret ++ c :: e.buf.drop e.caret := rfl

theorem ins_caret (c : Char) (e : Edit) : (e.ins c).caret = e.caret + 1 := rfl

theorem ins_length (c : Char) (e : Edit) (h : e.WF) : (e.ins c).buf.length = e.buf.length + 1 := by
  simp only [WF] at h
  simp [ins, List.length_take, List.length_drop]
  omega

theorem ins_wf (c : Char) (e : Edit) (h : e.WF) : (e.ins c).WF := by
  have := ins_length c e h
  simp only [WF] at h ⊢
  rw [this]; simp [ins]; omega

theorem bksp_start (e : Edit) (h : e.caret = 0) : e.bksp = e := by
  simp [bksp, h]

theorem bksp_length (e : Edit) (h : e.WF) (h0 : e.caret ≠ 0) :
    e.bksp.buf.length + 1 = e.buf.length := by
  simp only [WF] at h
  simp [bksp, h0, List.length_take, List.length_drop]
  omega

theorem bksp_wf (e : Edit) (h : e.WF) : e.bksp.WF := by
  by_cases h0 : e.caret = 0
  · rw [bksp_start e h0]; exact h
  · have := bksp_length e h h0
    simp only [WF] at h ⊢
    have hc : e.bksp.caret = e.caret - 1 := by simp [bksp, h0]
    omega

theorem left_wf (e : Edit) (h : e.WF) : e.left.WF := by
  simp only [WF, left] at h ⊢; omega

theorem right_wf (e : Edit) : e.right.WF := by
  simp only [WF, right]; omega

theorem insStr_wf : ∀ (s : List Char) (e : Edit), e.WF → (insStr s e).WF
  | [], _, h => h
  | c :: cs, e, h => insStr_wf cs (e.ins c) (ins_wf c e h)

/-- **The edit theorem.** Insert, then delete, at the caret restores the edit buffer and the
caret. -/
theorem bksp_ins (c : Char) (e : Edit) (h : e.WF) : (e.ins c).bksp = e := by
  obtain ⟨buf, k⟩ := e
  simp only [WF] at h
  have hl : (buf.take k).length = k := by simp [List.length_take]; omega
  simp only [ins, bksp, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Edit.mk.injEq, and_true]
  rw [List.take_left' hl]
  have hd : (buf.take k ++ c :: buf.drop k).drop (k + 1) = buf.drop k := by
    rw [List.drop_append, hl]
    simp
    omega
  rw [hd, List.take_append_drop]

/-- Typing the characters `s`, then pressing Backspace once per character, restores the
buffer and the caret. -/
theorem bkspN_insStr : ∀ (s : List Char) (e : Edit), e.WF → bkspN s.length (insStr s e) = e
  | [], _, _ => rfl
  | c :: cs, e, h => by
    have ih := bkspN_insStr cs (e.ins c) (ins_wf c e h)
    -- `bkspN (n+1) x = bksp (bkspN n x)`
    have peel : ∀ (n : Nat) (x : Edit), bkspN (n + 1) x = (bkspN n x).bksp := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ m ihm => intro x; simp only [bkspN] at ihm ⊢; exact ihm x.bksp
    simp only [insStr, List.length_cons]
    rw [peel, ih, bksp_ins c e h]

/-- Backspace, then typing the deleted character again, restores the buffer and the caret. -/
theorem ins_bksp (e : Edit) (h : e.WF) (h0 : 0 < e.caret) :
    e.bksp.ins (e.buf[e.caret - 1]'(by simp only [WF] at h; omega)) = e := by
  obtain ⟨buf, k⟩ := e
  simp only [WF] at h h0
  have hk : k ≠ 0 := by omega
  have hl : (buf.take (k - 1)).length = k - 1 := by simp [List.length_take]; omega
  simp only [bksp, hk, ↓reduceIte, ins, Edit.mk.injEq]
  refine ⟨?_, by omega⟩
  rw [List.take_left' hl]
  have hd : (buf.take (k - 1) ++ buf.drop k).drop (k - 1) = buf.drop k := by
    rw [List.drop_left' hl]
  rw [hd]
  have hs : buf.drop (k - 1) = buf[k - 1]'(by omega) :: buf.drop k := by
    have := List.drop_eq_getElem_cons (l := buf) (i := k - 1) (by omega)
    rw [this]
    have e1 : k - 1 + 1 = k := by omega
    rw [e1]
  rw [← hs, List.take_append_drop]

/-- Negative control: a Backspace that deletes the character but leaves the caret where it
was. Insert-then-delete with it does not restore the caret. -/
def bkspNoMove (e : Edit) : Edit :=
  if e.caret = 0 then e else ⟨e.buf.take (e.caret - 1) ++ e.buf.drop e.caret, e.caret⟩

theorem bkspNoMove_breaks : ∃ (c : Char) (e : Edit), e.WF ∧ (e.ins c).bkspNoMove ≠ e :=
  ⟨'a', ⟨[], 0⟩, by simp [WF], by decide⟩

/-! ### VP-B9: the second edit key set (Delete, Home, End)

* `del`: Delete removes the character after the caret (`buf[caret]`); the caret stays; at the
  end of the buffer nothing happens.
* `home`, `end_`: the caret goes to the start / the end of the buffer.

Theorems: `del_wf`, `home_wf`, `end_wf` (every new operation keeps the caret inside the
buffer); `del_end` (Delete at the end changes nothing); `del_length` (Delete elsewhere removes
one character); `del_caret` (Delete never moves the caret); `del_eq_right_bksp` (on a
well-formed buffer Delete is Right then Backspace); `del_left_ins` (**the Delete theorem**:
type a character, move left over it, press Delete: buffer and caret restored);
`home_caret`, `end_caret`, `home_buf`, `end_buf` (Home/End move only the caret). Negative
control `delBack_breaks`: a Delete that removes the character *before* the caret fails the
Delete theorem. -/

/-- Delete: remove the character after the caret; the caret stays. At the end, nothing. -/
def del (e : Edit) : Edit :=
  if e.caret < e.buf.length then ⟨e.buf.take e.caret ++ e.buf.drop (e.caret + 1), e.caret⟩ else e

/-- Home: caret to the start. -/
def home (e : Edit) : Edit := ⟨e.buf, 0⟩

/-- End: caret to the end. -/
def end_ (e : Edit) : Edit := ⟨e.buf, e.buf.length⟩

theorem home_buf (e : Edit) : e.home.buf = e.buf := rfl
theorem end_buf (e : Edit) : e.end_.buf = e.buf := rfl
theorem home_caret (e : Edit) : e.home.caret = 0 := rfl
theorem end_caret (e : Edit) : e.end_.caret = e.buf.length := rfl

theorem home_wf (e : Edit) : e.home.WF := by simp [WF, home]
theorem end_wf (e : Edit) : e.end_.WF := by simp [WF, end_]

theorem del_end (e : Edit) (h : e.buf.length ≤ e.caret) : e.del = e := by
  simp [del]; omega

theorem del_caret (e : Edit) : e.del.caret = e.caret := by
  unfold del; split <;> rfl

theorem del_length (e : Edit) (h : e.caret < e.buf.length) :
    e.del.buf.length + 1 = e.buf.length := by
  simp [del, h, List.length_take, List.length_drop]
  omega

theorem del_wf (e : Edit) (h : e.WF) : e.del.WF := by
  by_cases hc : e.caret < e.buf.length
  · have := del_length e hc
    simp only [WF]; rw [del_caret]; omega
  · rw [del_end e (by omega)]; exact h

/-- Before the end of the buffer, Delete is Right followed by Backspace. (At the end the two
differ: Delete does nothing, Right stays and Backspace deletes the last character.) -/
theorem del_eq_right_bksp (e : Edit) (hc : e.caret < e.buf.length) : e.del = e.right.bksp := by
  obtain ⟨buf, k⟩ := e
  simp only at hc
  have hm : min (k + 1) buf.length = k + 1 := by omega
  simp [del, right, bksp, hc, hm]

/-- **The Delete theorem.** Type a character, move left over it, press Delete: the buffer and
the caret are restored. -/
theorem del_left_ins (c : Char) (e : Edit) (h : e.WF) : (e.ins c).left.del = e := by
  obtain ⟨buf, k⟩ := e
  simp only [WF] at h
  have hl : (buf.take k).length = k := by simp [List.length_take]; omega
  have hlen : k < (buf.take k ++ c :: buf.drop k).length := by
    simp [List.length_take, List.length_drop]; omega
  simp only [ins, left, del, Nat.add_sub_cancel, hlen, ↓reduceIte, Edit.mk.injEq, and_true]
  rw [List.take_left' hl]
  have hd : (buf.take k ++ c :: buf.drop k).drop (k + 1) = buf.drop k := by
    rw [List.drop_append, hl]
    simp
    omega
  rw [hd, List.take_append_drop]

/-- Negative control: a "Delete" that removes the character before the caret and keeps the
caret. Type-left-Delete with it does not restore the buffer. -/
def delBack (e : Edit) : Edit :=
  if e.caret = 0 then e else ⟨e.buf.take (e.caret - 1) ++ e.buf.drop e.caret, e.caret⟩

theorem delBack_breaks : ∃ (c : Char) (e : Edit), e.WF ∧ (e.ins c).left.delBack ≠ e :=
  ⟨'a', ⟨['b'], 1⟩, by simp [WF], by decide⟩

end Edit
end Nav
