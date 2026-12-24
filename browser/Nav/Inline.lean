import Layout.Dom
import Nav.Paint

/-! VP-B6: inline element boxes.

The VP-B3 layout core flattens inline content into atoms and keeps no element boundaries;
VP-B6 leaves it unchanged (`Layout/Core.lean` byte-identical). Instead every inline element
gets an id in `Dom.gen` (`Out.inls`, pre-order, so a parent's id is below its children's),
and every glyph cell carries, in its colour above bit 64, the id of its innermost inline
element (`inlOf`) and an edge flag (`edgeOf`: 1 = the element's left border+padding spacer,
2 = its right one). After layout, the box of inline element `e` on a line (its *fragment*) is
the hull of the cells on that line whose chain of inline elements contains `e`, grown by
`e`'s top and bottom border+padding. Horizontally the border+padding are already inside the
hull: they are the spacer cells on the line holding the element's first or last cell
(CSS `box-decoration-break: slice`).

Theorems:
* `frag_contains`: for every cell and every inline element in its chain, the fragment list
  of the line has a fragment of that element that contains the cell.
* `frag_sound`: every fragment belongs to an element in the chain of some cell of the line.
* `line_frag_contains`: the same as `frag_contains`, stated on a laid-out line box: every
  glyph cell child of a line lies inside a fragment of each inline element enclosing it.
* `items6_noFrags`, `regions6_nodes`: with no fragments, the B6 display list is the B5 one;
  the B6 region list is one walk in paint order (each line's fragments right after the line
  box, before its glyph cells). -/
namespace Nav
open Layout

def inlOf (c : Nat) : Nat := c / 2^64 / 4
def edgeOf (c : Nat) : Nat := c / 2^64 % 4

/-- The chain of inline element ids from `i` outwards (innermost first); `par[i-1]` is the
parent id of `i` (0 = none). Structural on `fuel`. -/
def chainF (par : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | f+1, i+1 => (i+1) :: chainF par f (par.getD i 0)

/-- A glyph cell of a line: its rectangle, its chain of inline elements, its edge flag. -/
structure Cell where
  r : Rect
  chain : List Nat
  edge : Nat := 0
  deriving Inhabited

/-- Edges of a rectangle: left, top, right, bottom. -/
structure Ed where
  l : Nat
  t : Nat
  r : Nat
  b : Nat
  deriving Repr, Inhabited

def Ed.ofRect (q : Rect) : Ed := ⟨q.x, q.y, q.x + q.w, q.y + q.h⟩
def Ed.join (a b : Ed) : Ed := ⟨min a.l b.l, min a.t b.t, max a.r b.r, max a.b b.b⟩
def Ed.rect (e : Ed) : Rect := ⟨e.l, e.t, e.r - e.l, e.b - e.t⟩
/-- `q` lies within the edges `e`. -/
def Ed.holds (e : Ed) (q : Rect) : Prop := e.l ≤ q.x ∧ q.x + q.w ≤ e.r ∧ e.t ≤ q.y ∧ q.y + q.h ≤ e.b

/-- Hull of a first rectangle and more. Structural on the list. -/
def hull : Ed → List Rect → Ed
  | e, [] => e
  | e, q :: qs => hull (e.join (Ed.ofRect q)) qs

theorem join_holds_left (e : Ed) (p q : Rect) (h : e.holds q) : (e.join (Ed.ofRect p)).holds q := by
  simp only [Ed.holds, Ed.join, Ed.ofRect] at *
  omega

theorem join_holds_right (e : Ed) (q : Rect) : (e.join (Ed.ofRect q)).holds q := by
  simp only [Ed.holds, Ed.join, Ed.ofRect]
  omega

theorem hull_mono : ∀ (e : Ed) (qs : List Rect) (q : Rect), e.holds q → (hull e qs).holds q
  | _, [], _, h => h
  | e, p :: ps, q, h => hull_mono (e.join (Ed.ofRect p)) ps q (join_holds_left e p q h)

theorem hull_holds : ∀ (e : Ed) (qs : List Rect) (q : Rect), q ∈ qs → (hull e qs).holds q
  | _, [], _, h => by simp at h
  | e, p :: ps, q, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h; exact hull_mono _ ps _ (join_holds_right e _)
    · exact hull_holds _ ps q h

/-- A fragment: inline element id and border box on one line. -/
structure Frag where
  id : Nat
  r : Rect
  /-- the line holds the element's left / right edge spacer (its first / last cell) -/
  first : Bool
  last : Bool
  deriving Repr, Inhabited

/-- The fragment of element `e` from its cells on the line (non-empty), grown by `vt` above
and `vb` below. -/
def fragOf (e vt vb : Nat) (c0 : Cell) (cs : List Cell) : Frag :=
  let h := hull (Ed.ofRect c0.r) (cs.map (·.r))
  let all := c0 :: cs
  { id := e, r := Ed.rect ⟨h.l, h.t - vt, h.r, h.b + vb⟩,
    first := all.any (fun c => c.chain.head? == some e && c.edge == 1),
    last := all.any (fun c => c.chain.head? == some e && c.edge == 2) }

/-- The fragments of a line, outer elements first (ascending id). `vert e` = the top and
bottom border+padding of element `e`. -/
def fragsOf (vert : Nat → Nat × Nat) (cells : List Cell) : List Frag :=
  let ids := ((cells.flatMap (·.chain)).eraseDups).mergeSort (fun a b => decide (a ≤ b))
  ids.filterMap fun e =>
    match cells.filter (fun c => c.chain.contains e) with
    | [] => none
    | c0 :: cs => some (fragOf e (vert e).1 (vert e).2 c0 cs)

theorem fragOf_holds (e vt vb : Nat) (c0 : Cell) (cs : List Cell) (c : Cell)
    (hc : c ∈ c0 :: cs) : c.r.inside (fragOf e vt vb c0 cs).r := by
  have hh : (hull (Ed.ofRect c0.r) (cs.map (·.r))).holds c.r := by
    simp only [List.mem_cons] at hc
    rcases hc with hc | hc
    · subst hc; apply hull_mono; simp [Ed.holds, Ed.ofRect]
    · exact hull_holds _ _ _ (List.mem_map_of_mem hc)
  simp only [fragOf, Ed.rect, Rect.inside]
  simp only [Ed.holds] at hh
  omega

/-- **The inline box contains its glyph cells.** For every cell of a line and every inline
element in the cell's chain, the line has a fragment of that element whose border box
contains the cell. -/
theorem frag_contains (vert : Nat → Nat × Nat) (cells : List Cell) (c : Cell) (e : Nat)
    (hc : c ∈ cells) (he : e ∈ c.chain) :
    ∃ f ∈ fragsOf vert cells, f.id = e ∧ c.r.inside f.r := by
  have hid : e ∈ ((cells.flatMap (·.chain)).eraseDups).mergeSort (fun a b => decide (a ≤ b)) := by
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨c, hc, he⟩
  have hcf : c ∈ cells.filter (fun c => c.chain.contains e) := by
    simp [List.mem_filter, hc, he]
  unfold fragsOf
  generalize hL : cells.filter (fun c => c.chain.contains e) = L at hcf
  match L, hcf with
  | c0 :: cs, hcf =>
    refine ⟨fragOf e (vert e).1 (vert e).2 c0 cs, ?_, rfl, fragOf_holds _ _ _ _ _ _ hcf⟩
    rw [List.mem_filterMap]
    exact ⟨e, hid, by simp only [hL]⟩

/-- Every fragment of a line belongs to an inline element enclosing some cell of the line. -/
theorem frag_sound (vert : Nat → Nat × Nat) (cells : List Cell) (f : Frag)
    (hf : f ∈ fragsOf vert cells) : ∃ c ∈ cells, f.id ∈ c.chain := by
  unfold fragsOf at hf
  rw [List.mem_filterMap] at hf
  obtain ⟨e, _, he⟩ := hf
  split at he
  · cases he
  · rename_i c0 cs hL
    cases he
    have : c0 ∈ cells.filter (fun c => c.chain.contains e) := by rw [hL]; exact List.mem_cons_self
    simp only [List.mem_filter, List.contains_iff_mem] at this
    exact ⟨c0, this.1, by simpa [fragOf] using this.2⟩

/-! ## Fragments of laid-out line boxes -/

/-- The page's inline element table (`Dom.Out.inls`): parent id and style per element. -/
abbrev Inls := Array (Nat × Css.Sty)

def chainOf (ins : Inls) (c : Nat) : List Nat := chainF (ins.map (·.1)) (ins.size + 1) (inlOf c)

/-- The glyph cells among a line box's children. -/
def cellsOf (ins : Inls) (kids : List LBox) : List Cell :=
  kids.filterMap fun
    | .node (.glyph c) b _ _ => some { r := b, chain := chainOf ins c, edge := edgeOf c }
    | _ => none

def styOf (ins : Inls) (e : Nat) : Css.Sty := (ins.getD (e - 1) (0, {})).2

/-- Top and bottom border+padding of inline element `e` (percentages count as 0). -/
def vertOf (ins : Inls) (e : Nat) : Nat × Nat :=
  let s := styOf ins e
  (s.bt.used + Dom.pxL s.pt, s.bb.used + Dom.pxL s.pb)

/-- The fragments of a line box (other boxes have none). -/
def lineFrags (ins : Inls) : LBox → List Frag
  | .node .line _ _ kids => fragsOf (vertOf ins) (cellsOf ins kids)
  | _ => []

/-- `frag_contains` on a laid-out line box: each glyph cell child lies inside a fragment of
every inline element enclosing it. -/
theorem line_frag_contains (ins : Inls) (b c : Rect) (kids : List LBox) (col : Nat) (gb gc : Rect)
    (gk : List LBox) (hk : LBox.node (.glyph col) gb gc gk ∈ kids) (e : Nat)
    (he : e ∈ chainOf ins col) :
    ∃ f ∈ lineFrags ins (.node .line b c kids), f.id = e ∧ gb.inside f.r := by
  have hc : ({ r := gb, chain := chainOf ins col, edge := edgeOf col } : Cell) ∈ cellsOf ins kids := by
    unfold cellsOf
    rw [List.mem_filterMap]
    exact ⟨_, hk, rfl⟩
  exact frag_contains _ _ _ e hc he

/-- What a fragment paints: the element's background and borders (CSS `slice`: the left
border only on the line with its first cell, the right one only on the line with its last). -/
def fragPaint (ins : Inls) (f : Frag) : List DItem :=
  let s := styOf ins f.id
  let s := if f.first then s else { s with bl := { s.bl with s := .none } }
  let s := if f.last then s else { s with br := { s.br with s := .none } }
  (Dom.paintElem s f.r).map untag

def fragRegion (ins : Inls) (f : Frag) : Region :=
  { x := f.r.x, y := f.r.y, w := f.r.w, h := f.r.h, link := linkOf (styOf ins f.id).color }

mutual
/-- VP-B6 display list: as `items`, plus each line's inline fragments (backgrounds and
borders) right before the line's glyph cells. -/
def items6 (fr : LBox → List DItem) : LBox → List DItem
  | .node k b c kids =>
    let here : List DItem := match k with
      | .elem s => (Dom.paintElem s b).map untag
      | .ink col => if b.w > 0 && b.h > 0 then [DItem.rect b.x b.y b.w b.h (rgbOf col)] else []
      | .glyph col => if imgOf col > 0 ∧ imgOf col < Dom.inputBase then [DItem.img b.x b.y b.w b.h (imgOf col)] else []
      | .line => fr (.node k b c kids)
      | _ => []
    here ++ items6L fr kids
def items6L (fr : LBox → List DItem) : List LBox → List DItem
  | [] => []
  | k :: ks => items6 fr k ++ items6L fr ks
end

mutual
/-- With no fragments the VP-B6 display list is the VP-B5 one. -/
theorem items6_noFrags (fr : LBox → List DItem) (h0 : ∀ l, fr l = []) :
    ∀ b : LBox, items6 fr b = items b
  | .node k b c kids => by
    have ih := items6L_noFrags fr h0 kids
    cases k <;> simp [items6, items, ih, h0]
theorem items6L_noFrags (fr : LBox → List DItem) (h0 : ∀ l, fr l = []) :
    ∀ bs : List LBox, items6L fr bs = itemsL bs
  | [] => by simp [items6L, itemsL]
  | b :: bs => by simp [items6L, itemsL, items6_noFrags fr h0 b, items6L_noFrags fr h0 bs]
end

/-- The regions of one box: its own region, then (for a line box) its fragments' regions. -/
def regionsHere6 (fr : LBox → List Region) (b : LBox) : List Region := regionHere b :: fr b

mutual
/-- VP-B6 hit regions: one per laid-out box, plus each line's fragments right after the line
box (so above the line box and below the line's glyph cells). -/
def regions6 (fr : LBox → List Region) : LBox → List Region
  | .node k b c kids => regionsHere6 fr (.node k b c kids) ++ regions6L fr kids
def regions6L (fr : LBox → List Region) : List LBox → List Region
  | [] => []
  | k :: ks => regions6 fr k ++ regions6L fr ks
end

mutual
/-- The VP-B6 region list is the pre-order walk `nodes` (the engine's paint order), each box
contributing its own region and then its fragments. -/
theorem regions6_nodes (fr : LBox → List Region) :
    ∀ b : LBox, regions6 fr b = (nodes b).flatMap (regionsHere6 fr)
  | .node k b c kids => by
    have ih := regions6L_nodes fr kids
    simp [regions6, nodes, ih]
theorem regions6L_nodes (fr : LBox → List Region) :
    ∀ bs : List LBox, regions6L fr bs = (nodesL bs).flatMap (regionsHere6 fr)
  | [] => by simp [regions6L, nodesL]
  | b :: bs => by simp [regions6L, nodesL, regions6_nodes fr b, regions6L_nodes fr bs]
end

/-- The page's display list and regions with inline fragments. -/
def pageItems (ins : Inls) (root : LBox) : List DItem :=
  items6 (fun l => (lineFrags ins l).flatMap (fragPaint ins)) root
def pageRegions (ins : Inls) (root : LBox) : List Region :=
  regions6 (fun l => (lineFrags ins l).map (fragRegion ins)) root

end Nav
