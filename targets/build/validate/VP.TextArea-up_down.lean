namespace VP.TextArea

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


theorem up_down (t : TA) (h : WF t) (hr : (rowCol t.buf t.caret).1 + 1 < (lines t.buf).length)
    (hc : (rowCol t.buf t.caret).2 ≤ ((lines t.buf).getD ((rowCol t.buf t.caret).1 + 1) []).length) :
    up (down t) = t :=
  by sorry

end VP.TextArea
