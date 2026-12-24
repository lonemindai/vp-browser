import Layout.Dom
import Nav.Hit

/-! VP-B5: what a laid-out page paints and where it can be clicked.

The engine (`Dom.render`) tags colours: bits 0-23 are the painted RGB, bits 24-43 the id of
the innermost enclosing `<a href>` (0 = none), bits 44-63 the id of an `<img>` (0 = not an
image), bits 64+ the VP-B6 inline tag (`Nav.inlOf`, `Nav.edgeOf` in Nav/Inline.lean). `items` walks the laid-out tree in the engine's paint order and returns the display
list with images: the rectangles of `Dom.paint`, colours untagged (theorem `rects_items`), and
one `img` item per image cell. `regionsOf` walks the same tree in the same order and returns
one hit region per box (`Nav.hitTest`). -/
namespace Nav
open Layout

def rgbOf (c : Nat) : Nat := c % 2^24
def linkOf (c : Nat) : Nat := c / 2^24 % 2^20
def imgOf (c : Nat) : Nat := c / 2^44 % 2^20

/-- One display item, page coordinates: a filled rectangle, or image `k` (id ≥ 1) drawn
with its top-left at `(x, y)` in a `w × h` cell. -/
inductive DItem where
  | rect (x y w h rgb : Nat)
  | img (x y w h k : Nat)
  deriving Repr, BEq, Inhabited

def untag : Dom.Cmd → DItem
  | .rect x y w h c => .rect x y w h (rgbOf c)

mutual
/-- The display list with images, in paint order (a box before its children). -/
def items : LBox → List DItem
  | .node k b _ kids =>
    let here : List DItem := match k with
      | .elem s => (Dom.paintElem s b).map untag
      | .ink c => if b.w > 0 && b.h > 0 then [DItem.rect b.x b.y b.w b.h (rgbOf c)] else []
      | .glyph c => if imgOf c > 0 ∧ imgOf c < Dom.inputBase then [DItem.img b.x b.y b.w b.h (imgOf c)] else []
      | _ => []
    here ++ itemsL kids
def itemsL : List LBox → List DItem
  | [] => []
  | k :: ks => items k ++ itemsL ks
end

/-- The rectangles of a display list (images dropped). -/
def rectsOf : List DItem → List DItem
  | [] => []
  | .rect x y w h c :: r => .rect x y w h c :: rectsOf r
  | .img .. :: r => rectsOf r

theorem rectsOf_append (a b : List DItem) : rectsOf (a ++ b) = rectsOf a ++ rectsOf b := by
  induction a with
  | nil => rfl
  | cons d a ih => cases d <;> simp [rectsOf, ih]

theorem rectsOf_map_untag (cs : List Dom.Cmd) : rectsOf (cs.map untag) = cs.map untag := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c; simp [untag, rectsOf, ih]

mutual
/-- Adding images changes nothing else: the rectangles of `items` are exactly the engine's
display list `Dom.paint`, in the same order, with colours untagged. -/
theorem rects_items : ∀ b : LBox, rectsOf (items b) = (Dom.paint b).map untag
  | .node k b c kids => by
    have ih := rects_itemsL kids
    cases k with
    | elem s => simp [items, Dom.paint, rectsOf_append, rectsOf_map_untag, ih]
    | ink col =>
      simp only [items, Dom.paint, rectsOf_append, ih, List.map_append]
      split <;> simp_all [rectsOf, untag]
    | glyph col =>
      simp only [items, Dom.paint, rectsOf_append, ih, List.map_append]
      split <;> simp [rectsOf]
    | anon => simp [items, Dom.paint, ih]
    | line => simp [items, Dom.paint, ih]
theorem rects_itemsL : ∀ bs : List LBox, rectsOf (itemsL bs) = (Dom.paintL bs).map untag
  | [] => by simp [itemsL, Dom.paintL, rectsOf]
  | b :: bs => by
    simp [itemsL, Dom.paintL, rectsOf_append, rects_items b, rects_itemsL bs]
end

mutual
/-- Hit regions, one per laid-out box, in paint order: the box's border rectangle and the
link id its colour carries (element boxes: the element's colour; glyph and ink boxes: the
text colour; line and anonymous boxes: no link). -/
def regionsOf : LBox → List Region
  | .node k b _ kids =>
    let lk := match k with
      | .elem s => linkOf s.color
      | .glyph c => linkOf c
      | .ink c => linkOf c
      | _ => 0
    { x := b.x, y := b.y, w := b.w, h := b.h, link := lk } :: regionsL kids
def regionsL : List LBox → List Region
  | [] => []
  | k :: ks => regionsOf k ++ regionsL ks
end

/-! ## Regions and paint follow one walk

`nodes` lists every laid-out box in pre-order (a box, then its children in order). The two
theorems below show that the engine's display list `Dom.paint` is that walk with each box's own
paint concatenated (`paint_nodes`), and that `regionsOf` is that walk with one region per box
(`regions_nodes`). So region `i` is the box whose paint is the `i`-th chunk of `Dom.paint`: a
region later in the list is a box painted later, which is what `hitTest_topmost` calls topmost. -/

mutual
def nodes : LBox → List LBox
  | .node k b c kids => .node k b c kids :: nodesL kids
def nodesL : List LBox → List LBox
  | [] => []
  | k :: ks => nodes k ++ nodesL ks
end

/-- What one box paints itself (without its children), exactly as in `Dom.paint`. -/
def paintHere : LBox → List Dom.Cmd
  | .node k b _ _ => match k with
    | .elem s => Dom.paintElem s b
    | .ink c => if b.w > 0 && b.h > 0 then [Dom.Cmd.rect b.x b.y b.w b.h c] else []
    | _ => []

/-- The hit region of one box, exactly as in `regionsOf`. -/
def regionHere : LBox → Region
  | .node k b _ _ =>
    { x := b.x, y := b.y, w := b.w, h := b.h,
      link := match k with
        | .elem s => linkOf s.color
        | .glyph c => linkOf c
        | .ink c => linkOf c
        | _ => 0 }

mutual
theorem paint_nodes : ∀ b : LBox, Dom.paint b = (nodes b).flatMap paintHere
  | .node k b c kids => by
    have ih := paintL_nodes kids
    cases k <;> simp [Dom.paint, nodes, paintHere, ih]
theorem paintL_nodes : ∀ bs : List LBox, Dom.paintL bs = (nodesL bs).flatMap paintHere
  | [] => by simp [Dom.paintL, nodesL]
  | b :: bs => by simp [Dom.paintL, nodesL, paint_nodes b, paintL_nodes bs]
end

mutual
theorem regions_nodes : ∀ b : LBox, regionsOf b = (nodes b).map regionHere
  | .node k b c kids => by
    have ih := regionsL_nodes kids
    cases k <;> simp [regionsOf, nodes, regionHere, ih]
theorem regionsL_nodes : ∀ bs : List LBox, regionsL bs = (nodesL bs).map regionHere
  | [] => by simp [regionsL, nodesL]
  | b :: bs => by simp [regionsL, nodesL, regions_nodes b, regionsL_nodes bs]
end

end Nav
