--@ns VP.InlineBlock
--@component L-CSS-INLINEBLOCK | ladder alternative: CSS inline-block boxes on a line and vertical-align (baseline/top/bottom)
inductive VA where
  | baseline
  | top
  | bottom
  deriving DecidableEq, Repr, Inhabited

/-- An inline-level box: width, ascent above its baseline, descent below it, and its vertical-align. -/
structure Box where
  w : Nat
  asc : Nat
  desc : Nat
  va : VA
  deriving DecidableEq, Repr, Inhabited

def h (b : Box) : Nat := b.asc + b.desc

/-- Line metrics from baseline-aligned boxes; top/bottom boxes only grow the line if taller than it. -/
def lineAsc (bs : List Box) : Nat := (bs.filter (·.va == .baseline)).foldl (fun m b => max m b.asc) 0
def lineDesc (bs : List Box) : Nat := (bs.filter (·.va == .baseline)).foldl (fun m b => max m b.desc) 0
def lineH (bs : List Box) : Nat := bs.foldl (fun m b => if b.va == .baseline then m else max m (h b)) (lineAsc bs + lineDesc bs)

/-- y of a box's top edge inside the line box (0 = line top). -/
def boxY (bs : List Box) (b : Box) : Nat :=
  match b.va with
  | .baseline => lineAsc bs - b.asc
  | .top => 0
  | .bottom => lineH bs - h b

/-- x positions: boxes placed left to right. -/
def xs : Nat → List Box → List Nat
  | _, [] => []
  | x, b :: bs => x :: xs (x + b.w) bs

def lineW (bs : List Box) : Nat := (bs.map (·.w)).sum

--@thm lineAsc_ge
theorem lineAsc_ge (bs : List Box) (b : Box) (hb : b ∈ bs) (hv : b.va = .baseline) : b.asc ≤ lineAsc bs
--@thm lineDesc_ge
theorem lineDesc_ge (bs : List Box) (b : Box) (hb : b ∈ bs) (hv : b.va = .baseline) : b.desc ≤ lineDesc bs
--@thm lineH_ge_base
theorem lineH_ge_base (bs : List Box) : lineAsc bs + lineDesc bs ≤ lineH bs
--@thm lineH_ge
theorem lineH_ge (bs : List Box) (b : Box) (hb : b ∈ bs) : h b ≤ lineH bs
--@thm baseline_box_inside
theorem baseline_box_inside (bs : List Box) (b : Box) (hb : b ∈ bs) (hv : b.va = .baseline) :
    boxY bs b + h b ≤ lineH bs
--@thm box_inside
theorem box_inside (bs : List Box) (b : Box) (hb : b ∈ bs) : boxY bs b + h b ≤ lineH bs
--@thm baselines_aligned
theorem baselines_aligned (bs : List Box) (a b : Box) (ha : a ∈ bs) (hb : b ∈ bs) (hva : a.va = .baseline)
    (hvb : b.va = .baseline) : boxY bs a + a.asc = boxY bs b + b.asc
--@thm xs_length
theorem xs_length (x : Nat) (bs : List Box) : (xs x bs).length = bs.length
--@thm xs_no_overlap
theorem xs_no_overlap (x : Nat) (bs : List Box) (i : Nat) (hi : i + 1 < bs.length) :
    (xs x bs)[i]! + bs[i]!.w ≤ (xs x bs)[i + 1]!
--@thm xs_last_end
theorem xs_last_end (x : Nat) (bs : List Box) (b : Box) : (xs x (bs ++ [b])).getLast? = some (x + lineW bs)
--@thm lineW_append
theorem lineW_append (a b : List Box) : lineW (a ++ b) = lineW a + lineW b
--@test
def L : List Box := [⟨10, 8, 2, .baseline⟩, ⟨20, 12, 4, .baseline⟩, ⟨5, 30, 0, .top⟩, ⟨7, 3, 3, .bottom⟩]
#guard lineAsc L = 12
#guard lineH L = 30
#guard L.map (boxY L) = [4, 0, 0, 24]
#guard xs 0 L = [0, 10, 30, 35]
#guard L.all (fun b => boxY L b + h b ≤ lineH L)
