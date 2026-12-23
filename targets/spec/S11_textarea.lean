--@ns VP.TextArea
--@component L-B10-TEXTAREA | ladder VP-B10: multi-line textarea editing (lines, caret row/column, Up/Down, Enter)
structure TA where
  buf : List Char
  caret : Nat
  deriving DecidableEq, Repr

def WF (t : TA) : Prop := t.caret ≤ t.buf.length

def lines (s : List Char) : List (List Char) :=
  s.foldr (fun c acc => if c = '\n' then [] :: acc else
    match acc with
    | l :: ls => (c :: l) :: ls
    | [] => [[c]]) [[]]

/-- Row and column of an offset. -/
def rowCol (s : List Char) (k : Nat) : Nat × Nat :=
  let pre := s.take k
  (pre.count '\n', (pre.reverse.takeWhile (· ≠ '\n')).length)

/-- Offset of (row, col), the column clamped to the row's length. -/
def offset (s : List Char) (row col : Nat) : Nat :=
  let ls := lines s
  ((ls.take row).map (fun l => l.length + 1)).sum + min col ((ls.getD row []).length)

def ins (c : Char) (t : TA) : TA := ⟨t.buf.take t.caret ++ c :: t.buf.drop t.caret, t.caret + 1⟩
def enter (t : TA) : TA := ins '\n' t

def down (t : TA) : TA :=
  let (r, c) := rowCol t.buf t.caret
  if r + 1 < (lines t.buf).length then ⟨t.buf, offset t.buf (r + 1) c⟩ else t

def up (t : TA) : TA :=
  let (r, c) := rowCol t.buf t.caret
  if r = 0 then t else ⟨t.buf, offset t.buf (r - 1) c⟩

--@thm lines_ne_nil
theorem lines_ne_nil (s : List Char) : lines s ≠ []
--@thm lines_length
theorem lines_length (s : List Char) : (lines s).length = s.count '\n' + 1
--@thm lines_no_newline
theorem lines_no_newline (s : List Char) : ∀ l ∈ lines s, '\n' ∉ l
--@thm lines_join
theorem lines_join (s : List Char) : ((lines s).map (fun l => l ++ ['\n'])).flatten = s ++ ['\n']
--@thm ins_wf
theorem ins_wf (c : Char) (t : TA) (h : WF t) : WF (ins c t)
--@thm ins_length
theorem ins_length (c : Char) (t : TA) (h : WF t) : (ins c t).buf.length = t.buf.length + 1
--@thm enter_lines
theorem enter_lines (t : TA) (h : WF t) : (lines (enter t).buf).length = (lines t.buf).length + 1
--@thm rowCol_zero
theorem rowCol_zero (s : List Char) : rowCol s 0 = (0, 0)
--@thm rowCol_row_lt
theorem rowCol_row_lt (s : List Char) (k : Nat) : (rowCol s k).1 < (lines s).length
--@thm offset_le
theorem offset_le (s : List Char) (row col : Nat) (h : row < (lines s).length) : offset s row col ≤ s.length
--@thm down_wf
theorem down_wf (t : TA) (h : WF t) : WF (down t)
--@thm up_wf
theorem up_wf (t : TA) (h : WF t) : WF (up t)
--@thm down_buf
theorem down_buf (t : TA) : (down t).buf = t.buf ∧ (up t).buf = t.buf
--@thm offset_rowCol
theorem offset_rowCol (s : List Char) (k : Nat) (h : k ≤ s.length) : offset s (rowCol s k).1 (rowCol s k).2 = k
--@thm up_down
theorem up_down (t : TA) (h : WF t) (hr : (rowCol t.buf t.caret).1 + 1 < (lines t.buf).length)
    (hc : (rowCol t.buf t.caret).2 ≤ ((lines t.buf).getD ((rowCol t.buf t.caret).1 + 1) []).length) :
    up (down t) = t
--@test
#guard lines "ab\ncd\n".toList = ["ab".toList, "cd".toList, []]
#guard rowCol "ab\ncd".toList 4 = (1, 1)
#guard offset "ab\ncd".toList 1 1 = 4
#guard (down ⟨"abc\nd".toList, 2⟩).caret = 5
#guard (up (down ⟨"abc\nd".toList, 0⟩)).caret = 0
#guard (List.range 12).all (fun k => let s := "ab\n\ncde\nf".toList; offset s (rowCol s k).1 (rowCol s k).2 == min k s.length)
#guard (List.range 10).all (fun k => let s := "ab\n\ncde\nf".toList; let t : TA := ⟨s, k⟩; decide (t.caret ≤ s.length) → (down t).caret ≤ s.length)
