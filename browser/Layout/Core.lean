import Css.Style
import Font.Face

/-!
# VP-B2/B3: block and inline box layout (CSS 2.2 §9.4.1 / §9.4.2 / §10.3.3 / §10.6.3 subset)

Coordinates are natural numbers (CSS px). The engine is a **no-overflow** engine: a child's
margin offset and border-box width are clamped into its parent's content box, a parent's
content height grows to its children's extent, and a glyph cell that does not fit its line box
is not placed (B3: glyphs are clipped whole, never moved).
These are deliberate deviations from CSS (REPORT §Deviations); they are what makes the
containment theorem (`Layout.Theorems.layout_contained`) true, and the theorem shows that no
layout path escapes them.

* `Box.blk s kids` : a block-level element box with computed style `s`.
* `Box.inl p atoms` : an anonymous block holding an inline formatting context (`p` = strut,
  text-indent, text-align of the block container).
* B3: every word is a list of glyph bitmaps; a line box's children are glyph cells, and a glyph
  cell's children are the ink rectangles of its bitmap scaled to the font size.
-/

namespace Layout
open Css

structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `a` lies inside `b` (edges may touch). -/
def Rect.inside (a b : Rect) : Prop :=
  b.x ≤ a.x ∧ a.x + a.w ≤ b.x + b.w ∧ b.y ≤ a.y ∧ a.y + a.h ≤ b.y + b.h

instance (a b : Rect) : Decidable (a.inside b) := by unfold Rect.inside; infer_instance

/-- Clamp `r` into `p` (move, then shrink). -/
def Rect.clampIn (r p : Rect) : Rect :=
  let x := min (max r.x p.x) (p.x + p.w)
  let y := min (max r.y p.y) (p.y + p.h)
  { x := x, y := y, w := min r.w (p.x + p.w - x), h := min r.h (p.y + p.h - y) }

/-- Text metrics of one run of glyphs: font size `fs` (px), the face's design height `ps` and
ascent `asc` (rows), the used line height `lh` (px) and letter spacing `ls` (px). -/
structure Met where
  fs : Nat
  ps : Nat
  asc : Nat
  lh : Nat
  ls : Nat
  deriving Repr, Inhabited, DecidableEq

/-- Design units → px: `u · fs / ps` (floor). Glyph bitmaps are scaled by nearest-neighbour
with this map, so pixel column `j` of a glyph covers px `[scl j, scl (j+1))` of its cell. -/
def scl (m : Met) (u : Nat) : Nat := u * m.fs / m.ps
def Met.ascPx (m : Met) : Nat := scl m m.asc
/-- Glyph cell height (the font's content area): `ps · fs / ps` (= `fs` when `ps > 0`). -/
def Met.hPx (m : Met) : Nat := scl m m.ps
def Met.descPx (m : Met) : Nat := m.hPx - m.ascPx
/-- Height above / below the baseline that the run contributes to its line box: the content
area plus half-leading (CSS 2.2 §10.8.1). A line height smaller than the content area is
treated as the content area (deviation D4: glyph cells always fit their line box). -/
def Met.above (m : Met) : Nat := m.ascPx + (m.lh - m.hPx) / 2
def Met.below (m : Met) : Nat := m.descPx + ((m.lh - m.hPx) - (m.lh - m.hPx) / 2)

/-- Inline atoms after white-space processing. -/
inductive Atom where
  /-- an unbreakable run of glyphs (bitmaps already chosen and case-transformed), metrics,
  text colour; `tls` = the letter spacing after the last glyph (at an element boundary the
  spacing between characters of different elements is the innermost common element's, CSS
  Text 3 §8.2) -/
  | word (gs : List Font.Bitmap) (m : Met) (color : Nat) (tls : Nat)
  /-- collapsible space of width `w`; `brk` = a line may break here -/
  | sp (w : Nat) (brk : Bool)
  /-- preserved space (white-space: pre / pre-wrap) of width `w`; `brk` = break after it -/
  | gap (w : Nat) (brk : Bool)
  /-- preserved tab: advance to the next multiple of `w` -/
  | tab (w : Nat) (brk : Bool)
  /-- forced break (`<br>`, preserved newline) -/
  | brk
  deriving Inhabited

inductive TAlign where
  | left | right | center
  deriving Repr, DecidableEq, Inhabited

/-- Paragraph parameters of an anonymous block holding an inline formatting context. -/
structure IPar where
  /-- strut (the block container's font): height above / below the baseline -/
  sa : Nat
  sd : Nat
  /-- text-indent (first line only, when `first`) -/
  ti : Css.Len
  ta : TAlign
  first : Bool
  deriving Inhabited

inductive Box where
  | blk (s : Sty) (kids : List Box)
  | inl (p : IPar) (atoms : List Atom)
  deriving Inhabited

inductive Kind where
  | elem (s : Sty)
  | anon
  | line
  /-- a glyph cell (text colour); its children are the ink rectangles of the bitmap -/
  | glyph (color : Nat)
  /-- one horizontal run of set pixels of a glyph bitmap, scaled (painted in `color`) -/
  | ink (color : Nat)
  deriving Inhabited

/-- A laid-out box: kind, border box, content box, children. -/
inductive LBox where
  | node (k : Kind) (border content : Rect) (kids : List LBox)
  deriving Inhabited

def LBox.border : LBox → Rect | .node _ b _ _ => b
def LBox.content : LBox → Rect | .node _ _ c _ => c
def LBox.kids : LBox → List LBox | .node _ _ _ k => k
def LBox.kind : LBox → Kind | .node k _ _ _ => k

/-! ## Inline layout: line breaking and line placement -/

/-- Advance of one glyph: scaled bitmap width plus letter spacing. -/
def advOf (m : Met) (g : Font.Bitmap) : Nat := scl m g.cols + m.ls

def wordW (m : Met) : List Font.Bitmap → Nat
  | [] => 0
  | g :: gs => advOf m g + wordW m gs

structure Item where
  xo : Nat
  gs : List Font.Bitmap
  m : Met
  color : Nat
  deriving Inhabited

structure LSpec where
  items : List Item
  a : Nat
  d : Nat
  /-- content width (end of the last word, gap or tab) -/
  w : Nat
  first : Bool
  deriving Inhabited

structure LAcc where
  items : List Item := []
  x : Nat := 0
  pendSp : Nat := 0
  canBrk : Bool := false
  started : Bool := false
  /-- end of the last content that does not hang (pre-wrap trailing spaces hang, CSS Text 3
  §4.1.3): used as the line width for text-align -/
  wEnd : Nat := 0
  a : Nat
  d : Nat
  first : Bool
  out : List LSpec := []

def LAcc.flush (sa sd : Nat) (s : LAcc) : LAcc :=
  { a := sa, d := sd, first := false,
    out := { items := s.items.reverse, a := s.a, d := s.d, w := s.wEnd, first := s.first } :: s.out }

/-- Greedy line breaking at break opportunities (collapsible spaces with `brk`, preserved
spaces with `brk`); structural on the atom list. `av0` is the width available on the first
line (content width minus text-indent), `av` on the others. -/
def breakLines (sa sd av0 av : Nat) : List Atom → LAcc → List LSpec
  | [], s => (if s.started then s.flush sa sd else s).out.reverse
  | .brk :: as, s => breakLines sa sd av0 av as (s.flush sa sd)
  | .sp w b :: as, s =>
    breakLines sa sd av0 av as
      (if s.started then { s with pendSp := (if s.pendSp == 0 then w else s.pendSp),
                                  canBrk := s.canBrk || b } else s)
  | .gap w b :: as, s =>
    breakLines sa sd av0 av as
      { s with x := s.x + s.pendSp + w, pendSp := 0, canBrk := b, started := true,
               wEnd := if b then s.wEnd else s.x + s.pendSp + w }
  | .tab w b :: as, s =>
    let x := s.x + s.pendSp
    breakLines sa sd av0 av as
      { s with x := (if w = 0 then x else (x / w + 1) * w), pendSp := 0, canBrk := b, started := true,
               wEnd := if b then s.wEnd else (if w = 0 then x else (x / w + 1) * w) }
  | .word gs m col tls :: as, s =>
    let ww := wordW m gs - m.ls + tls
    let lim := if s.first then av0 else av
    let s := if s.started && s.canBrk && s.x + s.pendSp + ww > lim then s.flush sa sd else s
    let xo := if s.started then s.x + s.pendSp else s.x
    breakLines sa sd av0 av as
      { s with items := { xo := xo, gs := gs, m := m, color := col } :: s.items,
               x := xo + ww, pendSp := 0, canBrk := false, started := true, wEnd := xo + ww,
               a := max s.a m.above, d := max s.d m.below }

/-- Horizontal pixel runs of a bitmap row: (row, first column, end column). Structural on the
column list. -/
def rowRuns (g : Font.Bitmap) (i : Nat) : List Nat → Option Nat → List (Nat × Nat × Nat)
  | [], none => []
  | [], some s => [(i, s, g.cols)]
  | j :: js, st =>
    if g.on i j then rowRuns g i js (match st with | some s => some s | none => some j)
    else match st with
      | some s => (i, s, j) :: rowRuns g i js none
      | none => rowRuns g i js none

def inkRuns (g : Font.Bitmap) : List (Nat × Nat × Nat) :=
  (List.range g.nrows).flatMap (fun i => rowRuns g i (List.range g.cols) none)

/-- The scaled rectangle of the pixel run (row `i`, columns `[j0, j1)`) in a cell at `cell`. -/
def inkRect (m : Met) (cell : Rect) (i j0 j1 : Nat) : Rect :=
  { x := cell.x + scl m j0, y := cell.y + scl m i, w := scl m j1 - scl m j0,
    h := scl m (i + 1) - scl m i }

/-- Ink boxes of one glyph. A run is kept only if it is a run of the bitmap's design grid
(`j0 < j1 ≤ cols`, `i < ps`); runs from the bitmap always are. -/
def inkBoxes (m : Met) (col cols : Nat) (cell : Rect) : List (Nat × Nat × Nat) → List LBox
  | [] => []
  | (i, j0, j1) :: rs =>
    let rest := inkBoxes m col cols cell rs
    if j0 < j1 ∧ j1 ≤ cols ∧ i < m.ps then
      let r := inkRect m cell i j0 j1
      .node (.ink col) r r [] :: rest
    else rest

def glyphBox (m : Met) (col : Nat) (cell : Rect) (g : Font.Bitmap) : LBox :=
  .node (.glyph col) cell cell (inkBoxes m col g.cols cell (inkRuns g))

/-- Layout variants. The engine is `Variant.prod`; the others exist only as negative controls
for the theorems (REPORT §Negative controls): `clamp := false` is CSS-faithful block overflow,
`advance := false` forgets to move the cursor below a box, `guard := false` places every glyph
cell even when it does not fit its line box (CSS-faithful text overflow). -/
structure Variant where
  clamp : Bool
  advance : Bool
  guard : Bool
  deriving Repr, DecidableEq

def Variant.prod : Variant := ⟨true, true, true⟩

/-- Glyph cells of one word, from pen position `px` on the line box `L` with baseline at
`L.y + a`. A cell that does not lie inside the line box is not placed (the glyph is clipped
whole; deviation D5). Structural on the glyph list. -/
def glyphRun (v : Variant) (L : Rect) (a : Nat) (m : Met) (col : Nat) :
    Nat → List Font.Bitmap → List LBox
  | _, [] => []
  | px, g :: gs =>
    let cell : Rect := { x := px, y := L.y + a - m.ascPx, w := scl m g.cols, h := m.hPx }
    let rest := glyphRun v L a m col (px + advOf m g) gs
    if v.guard = false ∨ cell.inside L then glyphBox m col cell g :: rest else rest

def lineKids (v : Variant) (L : Rect) (a x0 : Nat) : List Item → List LBox
  | [] => []
  | it :: its => glyphRun v L a it.m it.color (x0 + it.xo) it.gs ++ lineKids v L a x0 its

/-- Start of a line's content relative to the line box: text-indent (first line) plus the
text-align offset. -/
def lineOff (cw ind : Nat) (ta : TAlign) (l : LSpec) : Nat :=
  let i0 := if l.first then ind else 0
  let room := cw - i0 - l.w
  i0 + (match ta with | .left => 0 | .right => room | .center => room / 2)

/-- Stack line boxes from `y` downward; returns the lines and the final y. `ind` is the
resolved text-indent, `ta` the alignment. -/
def placeLines (v : Variant) (cx cw ind : Nat) (ta : TAlign) : List LSpec → Nat → List LBox × Nat
  | [], y => ([], y)
  | l :: ls, y =>
    let L : Rect := { x := cx, y := y, w := cw, h := l.a + l.d }
    let (rest, y') := placeLines v cx cw ind ta ls (y + (l.a + l.d))
    (.node .line L L (lineKids v L l.a (cx + lineOff cw ind ta l) l.items) :: rest, y')

/-! ## Block layout -/

/-- Unclamped horizontal geometry (CSS 2.2 §10.3.3): margin-left and border-box width. -/
def hgeom (s : Sty) (cw : Nat) : Nat × Nat :=
  let a := s.bl.used + s.pl.res cw 0
  let b := s.pr.res cw 0 + s.br.used
  let mlv := s.ml.res cw 0
  let mrv := s.mr.res cw 0
  match s.w with
  | .auto => (mlv, cw - mlv - mrv)
  | w =>
    let want := w.res cw 0 + a + b
    match s.ml, s.mr with
    | .auto, .auto => ((cw - want) / 2, want)
    | .auto, _ => (cw - want - mrv, want)
    | _, _ => (mlv, want)

/-- Step of the block-sibling stacker; structural on the list. `lay` lays out one box given
(cx, cw, cursor, pending bottom margin) and returns (box, new cursor, new pending margin). -/
def layList (lay : Box → Nat → Nat → Nat → Nat → LBox × Nat × Nat) (cx cw : Nat) :
    List Box → Nat → Nat → List LBox × Nat × Nat
  | [], cur, pend => ([], cur, pend)
  | b :: bs, cur, pend =>
    let r := lay b cx cw cur pend
    let r2 := layList lay cx cw bs r.2.1 r.2.2
    (r.1 :: r2.1, r2.2.1, r2.2.2)

/-- Content height: the specified height if it is a length and at least the children's
extent, else the extent (deviation: CSS lets content overflow a fixed height). -/
def hOf (h : Len) (ext : Nat) : Nat :=
  match h with
  | .px v => max v ext
  | _ => ext

/-- Lay out one box. `n` is a depth budget (≥ the tree depth when called from `layoutRoot`;
if it ran out the box would be laid out as an empty anonymous box: defined, never a crash).
Vertical margins between siblings collapse to their maximum (CSS 2.2 §8.3.1, positive
margins); margins never collapse through a parent (deviation, REPORT). -/
def layBoxV (v : Variant) : Nat → Box → Nat → Nat → Nat → Nat → LBox × Nat × Nat
  | 0, _, cx, _, cur, pend => (.node .anon ⟨cx, cur, 0, 0⟩ ⟨cx, cur, 0, 0⟩ [], cur, pend)
  | n+1, .blk s kids, cx, cw, cur, pend =>
    let g := hgeom s cw
    let ml := if v.clamp then min g.1 cw else g.1
    let bw := if v.clamp then min g.2 (cw - ml) else g.2
    let bx := cx + ml
    let by_ := cur + max pend (s.mt.res cw 0)
    let la := s.bl.used + s.pl.res cw 0
    let lb := s.pr.res cw 0 + s.br.used
    let top := s.bt.used + s.pt.res cw 0
    let ix := bx + min la bw
    let iw := bw - la - lb
    let iy := by_ + top
    let r := layList (layBoxV v n) ix iw kids iy 0
    let ih := hOf s.h (r.2.1 + r.2.2 - iy)
    let bh := top + ih + s.pb.res cw 0 + s.bb.used
    (.node (.elem s) ⟨bx, by_, bw, bh⟩ ⟨ix, iy, iw, ih⟩ r.1,
      (if v.advance then by_ + bh else by_), s.mb.res cw 0)
  | _+1, .inl p atoms, cx, cw, cur, pend =>
    let y0 := cur + pend
    let ind := p.ti.res cw 0
    let r := placeLines v cx cw ind p.ta
      (breakLines p.sa p.sd (cw - ind) cw atoms { a := p.sa, d := p.sd, first := p.first }) y0
    let R : Rect := ⟨cx, y0, cw, r.2 - y0⟩
    (.node .anon R R r.1, y0 + (r.2 - y0), 0)

/-- The engine's layout function. -/
def layBox : Nat → Box → Nat → Nat → Nat → Nat → LBox × Nat × Nat := layBoxV .prod

mutual
/-- Box depth (fuel for `layBox`); structural. -/
def Box.depth : Box → Nat
  | .blk _ kids => depthL kids + 1
  | .inl _ _ => 1
def depthL : List Box → Nat
  | [] => 0
  | k :: ks => max k.depth (depthL ks)
end

/-- Lay out the root element box in the initial containing block of width `vw`. -/
def layoutRoot (vw : Nat) (b : Box) : LBox × Nat :=
  let r := layBox (b.depth + 1) b 0 vw 0 0
  (r.1, r.2.1)

end Layout
