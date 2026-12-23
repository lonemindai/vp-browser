namespace VP.InlineBlock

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


theorem baselines_aligned (bs : List Box) (a b : Box) (ha : a ∈ bs) (hb : b ∈ bs) (hva : a.va = .baseline)
    (hvb : b.va = .baseline) : boxY bs a + a.asc = boxY bs b + b.asc :=
  by sorry

end VP.InlineBlock
