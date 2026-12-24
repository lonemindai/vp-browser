import Layout.Core

/-!
# VP-B2/B3: proven layout properties (bar 3)

* **B3, glyph bitmaps inside their line box** (`glyphs_inside_line_boxes`,
  `layoutRoot_glyphs_inside_line_boxes`): in every box tree the engine lays out, every glyph
  cell placed on a line box, and every ink rectangle of every glyph bitmap (each scaled pixel
  run), lies inside that line box. Negative control `noguard_violates`.

* **Containment** (`layout_contained`, `layoutRoot_contained`): in every box tree the engine
  produces, every child's border box lies inside its parent's content box (edges may touch),
  at every level: element boxes, anonymous blocks, line boxes and glyph runs.
* **No overlap of block siblings** (`layout_noOverlap`, `layoutRoot_noOverlap`): the children of
  every element box and every anonymous block are stacked: for any two children a before b,
  a's border box ends at or above the top of b's border box (bottom(a) ≤ top(b)).
* **Negative controls** (`noclamp_violates`, `noadvance_violates`): the CSS-faithful overflow
  variant breaks containment, and a variant that does not move the cursor below a box breaks
  no-overlap; both shown on concrete inputs, so the two theorems are not vacuous.
-/

namespace Layout
open Css

/-- Every child's border box lies inside its parent's content box, recursively. -/
inductive Contained : LBox → Prop
  | mk (k : Kind) (b c : Rect) (kids : List LBox)
      (hin : ∀ x ∈ kids, x.border.inside c)
      (hrec : ∀ x ∈ kids, Contained x) : Contained (.node k b c kids)

/-- Children stacked top to bottom: bottom(a) ≤ top(b) for every earlier a and later b. -/
def Stacked (l : List LBox) : Prop :=
  l.Pairwise (fun a b => a.border.y + a.border.h ≤ b.border.y)

/-- Kinds whose children are block-level (element boxes and anonymous blocks). -/
def Kind.blockish : Kind → Bool
  | .elem _ => true
  | .anon => true
  | _ => false

/-- The children of every element box and every anonymous block are stacked, recursively. -/
inductive NoOverlap : LBox → Prop
  | mk (k : Kind) (b c : Rect) (kids : List LBox)
      (hst : k.blockish = true → Stacked kids)
      (hrec : ∀ x ∈ kids, NoOverlap x) : NoOverlap (.node k b c kids)

def Kind.isLine : Kind → Bool
  | .line => true
  | _ => false

/-- A glyph cell: border = content = the cell, and every child is an ink leaf (no children)
whose rectangle lies inside the cell. -/
def GlyphOK (g : LBox) : Prop :=
  ∃ col cell inks, g = .node (.glyph col) cell cell inks ∧
    ∀ i ∈ inks, ∃ c r, i = .node (.ink c) r r [] ∧ r.inside cell

/-- Every line box has border = content, and each of its children is a glyph cell (`GlyphOK`)
lying inside the line box; recursively. -/
inductive LinesOK : LBox → Prop
  | mk (k : Kind) (b c : Rect) (kids : List LBox)
      (hl : k.isLine = true → b = c ∧ ∀ g ∈ kids, GlyphOK g ∧ g.border.inside b)
      (hrec : ∀ x ∈ kids, LinesOK x) : LinesOK (.node k b c kids)

@[simp] theorem LBox.border_node (k : Kind) (b c : Rect) (kids : List LBox) :
    (LBox.node k b c kids).border = b := rfl

/-- `r` lies in the vertical band [y0, y1] of the column [cx, cx + cw]. -/
def InBand (r : Rect) (cx cw y0 y1 : Nat) : Prop :=
  cx ≤ r.x ∧ r.x + r.w ≤ cx + cw ∧ y0 ≤ r.y ∧ r.y + r.h ≤ y1

theorem InBand.mono {r : Rect} {cx cw a b a' b' : Nat} (h : InBand r cx cw a b)
    (ha : a' ≤ a) (hb : b ≤ b') : InBand r cx cw a' b' := by
  unfold InBand at *; omega

theorem InBand.inside {r : Rect} {cx cw a b : Nat} (h : InBand r cx cw a b) (hab : a ≤ b) :
    r.inside ⟨cx, a, cw, b - a⟩ := by
  unfold InBand at h; unfold Rect.inside; simp only; omega

theorem clampIn_inside (r p : Rect) : (r.clampIn p).inside p := by
  unfold Rect.clampIn Rect.inside
  simp only
  omega

theorem inside_trans {a b c : Rect} (h1 : a.inside b) (h2 : b.inside c) : a.inside c := by
  unfold Rect.inside at *; omega

/-- Nearest-neighbour scaling is monotone: `a ≤ b → a·fs/ps ≤ b·fs/ps`. -/
theorem scl_mono (m : Met) {a b : Nat} (h : a ≤ b) : scl m a ≤ scl m b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- **Pixel placement.** The scaled rectangle of a pixel run (row `i < ps`, columns
`j0 ≤ j1 ≤ cols`) lies inside a cell of width `scl cols` and height `scl ps`. -/
theorem inkRect_inside (m : Met) (cell : Rect) (cols i j0 j1 : Nat)
    (hw : cell.w = scl m cols) (hh : cell.h = scl m m.ps)
    (h01 : j0 ≤ j1) (h1 : j1 ≤ cols) (hi : i < m.ps) :
    (inkRect m cell i j0 j1).inside cell := by
  have a1 := scl_mono m h01
  have a2 := scl_mono m h1
  have a3 := scl_mono m (Nat.le_add_right i 1)
  have a4 := scl_mono m (show i + 1 ≤ m.ps by omega)
  unfold inkRect Rect.inside
  simp only
  omega

theorem inkBoxes_ok (m : Met) (col cols : Nat) (cell : Rect)
    (hw : cell.w = scl m cols) (hh : cell.h = scl m m.ps) :
    ∀ (rs : List (Nat × Nat × Nat)) (x : LBox), x ∈ inkBoxes m col cols cell rs →
      ∃ c r, x = .node (.ink c) r r [] ∧ r.inside cell
  | [], x, hx => by simp [inkBoxes] at hx
  | (i, j0, j1) :: rs, x, hx => by
    simp only [inkBoxes] at hx
    split at hx
    · rename_i hc
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨col, _, rfl, inkRect_inside m cell cols i j0 j1 hw hh (Nat.le_of_lt hc.1) hc.2.1 hc.2.2⟩
      · exact inkBoxes_ok m col cols cell hw hh rs x hx
    · exact inkBoxes_ok m col cols cell hw hh rs x hx

/-- Everything a placed glyph cell guarantees. -/
def GlyphFacts (L : Rect) (x : LBox) : Prop :=
  GlyphOK x ∧ x.border.inside L ∧ Contained x ∧ NoOverlap x ∧ LinesOK x

theorem leaf_facts (c : Nat) (r : Rect) :
    Contained (.node (.ink c) r r []) ∧ NoOverlap (.node (.ink c) r r []) ∧
    LinesOK (.node (.ink c) r r []) :=
  ⟨Contained.mk _ _ _ _ (by simp) (by simp), NoOverlap.mk _ _ _ _ (by simp [Kind.blockish]) (by simp),
   LinesOK.mk _ _ _ _ (by simp [Kind.isLine]) (by simp)⟩

theorem glyphBox_facts (L : Rect) (m : Met) (col : Nat) (cell : Rect) (g : Font.Bitmap)
    (hw : cell.w = scl m g.cols) (hh : cell.h = scl m m.ps) (hin : cell.inside L) :
    GlyphFacts L (glyphBox m col cell g) := by
  have hk := inkBoxes_ok m col g.cols cell hw hh (inkRuns g)
  refine ⟨⟨col, cell, _, rfl, hk⟩, hin, ?_, ?_, ?_⟩
  · refine Contained.mk _ _ _ _ ?_ ?_
    · intro x hx; obtain ⟨c, r, rfl, hr⟩ := hk x hx; exact hr
    · intro x hx; obtain ⟨c, r, rfl, _⟩ := hk x hx; exact (leaf_facts c r).1
  · refine NoOverlap.mk _ _ _ _ (by simp [Kind.blockish]) ?_
    intro x hx; obtain ⟨c, r, rfl, _⟩ := hk x hx; exact (leaf_facts c r).2.1
  · refine LinesOK.mk _ _ _ _ (by simp [Kind.isLine]) ?_
    intro x hx; obtain ⟨c, r, rfl, _⟩ := hk x hx; exact (leaf_facts c r).2.2

theorem glyphRun_facts (L : Rect) (a : Nat) (m : Met) (col : Nat) :
    ∀ (px : Nat) (gs : List Font.Bitmap) (x : LBox), x ∈ glyphRun .prod L a m col px gs →
      GlyphFacts L x
  | _, [], x, hx => by simp [glyphRun] at hx
  | px, g :: gs, x, hx => by
    simp only [glyphRun] at hx
    split at hx
    · rename_i hc
      have hin : ({ x := px, y := L.y + a - m.ascPx, w := scl m g.cols, h := m.hPx } : Rect).inside L := by
        rcases hc with hc | hc
        · exact absurd hc (by decide)
        · exact hc
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact glyphBox_facts L m col _ g rfl rfl hin
      · exact glyphRun_facts L a m col _ gs x hx
    · exact glyphRun_facts L a m col _ gs x hx

theorem lineKids_facts (L : Rect) (a x0 : Nat) :
    ∀ (its : List Item) (x : LBox), x ∈ lineKids .prod L a x0 its → GlyphFacts L x
  | [], x, hx => by simp [lineKids] at hx
  | it :: its, x, hx => by
    simp only [lineKids, List.mem_append] at hx
    rcases hx with hx | hx
    · exact glyphRun_facts L a it.m it.color _ it.gs x hx
    · exact lineKids_facts L a x0 its x hx

/-- What one laid-out box guarantees to its parent's stacker. -/
def BoxOK (cx cw cur : Nat) (r : LBox × Nat × Nat) : Prop :=
  InBand r.1.border cx cw cur r.2.1 ∧ cur ≤ r.2.1 ∧ Contained r.1 ∧ NoOverlap r.1 ∧ LinesOK r.1

theorem layList_ok (lay : Box → Nat → Nat → Nat → Nat → LBox × Nat × Nat)
    (hlay : ∀ b cx cw cur pend, BoxOK cx cw cur (lay b cx cw cur pend)) (cx cw : Nat) :
    ∀ (bs : List Box) (cur pend : Nat),
      (∀ x ∈ (layList lay cx cw bs cur pend).1,
          InBand x.border cx cw cur (layList lay cx cw bs cur pend).2.1 ∧ Contained x ∧ NoOverlap x ∧
          LinesOK x) ∧
      cur ≤ (layList lay cx cw bs cur pend).2.1 ∧
      Stacked (layList lay cx cw bs cur pend).1
  | [], cur, pend => by
    simp [layList, Stacked]
  | b :: bs, cur, pend => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hlay b cx cw cur pend
    obtain ⟨t1, t2, t3⟩ := layList_ok lay hlay cx cw bs (lay b cx cw cur pend).2.1 (lay b cx cw cur pend).2.2
    simp only [layList]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨h1.mono (Nat.le_refl _) t2, h3, h4, h5⟩
      · obtain ⟨a1, a2, a3, a4⟩ := t1 x hx
        exact ⟨a1.mono h2 (Nat.le_refl _), a2, a3, a4⟩
    · omega
    · unfold Stacked
      refine List.Pairwise.cons ?_ t3
      intro y hy
      have := (t1 y hy).1
      unfold InBand at this h1
      omega

theorem placeLines_ok (cx cw ind : Nat) (ta : TAlign) :
    ∀ (ls : List LSpec) (y : Nat),
      y ≤ (placeLines .prod cx cw ind ta ls y).2 ∧
      (∀ x ∈ (placeLines .prod cx cw ind ta ls y).1,
          InBand x.border cx cw y (placeLines .prod cx cw ind ta ls y).2 ∧ Contained x ∧
          NoOverlap x ∧ LinesOK x) ∧
      Stacked (placeLines .prod cx cw ind ta ls y).1
  | [], y => by simp [placeLines, Stacked]
  | l :: ls, y => by
    obtain ⟨t1, t2, t3⟩ := placeLines_ok cx cw ind ta ls (y + (l.a + l.d))
    simp only [placeLines]
    refine ⟨by omega, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have G := lineKids_facts ⟨cx, y, cw, l.a + l.d⟩ l.a (cx + lineOff cw ind ta l) l.items
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold InBand; simp only [LBox.border_node]; (try dsimp only); omega
        · refine Contained.mk _ _ _ _ ?_ ?_
          · intro g hg; exact (G g hg).2.1
          · intro g hg; exact (G g hg).2.2.1
        · refine NoOverlap.mk _ _ _ _ (by simp [Kind.blockish]) ?_
          intro g hg; exact (G g hg).2.2.2.1
        · refine LinesOK.mk _ _ _ _ ?_ ?_
          · intro _; exact ⟨rfl, fun g hg => ⟨(G g hg).1, (G g hg).2.1⟩⟩
          · intro g hg; exact (G g hg).2.2.2.2
      · obtain ⟨a1, a2, a3, a4⟩ := t2 x hx
        exact ⟨a1.mono (by omega) (Nat.le_refl _), a2, a3, a4⟩
    · unfold Stacked
      refine List.Pairwise.cons ?_ t3
      intro z hz
      have := (t2 z hz).1
      unfold InBand at this
      simp only [LBox.border_node]
      omega

theorem Variant.prod_clamp : Variant.prod.clamp = true := rfl
theorem Variant.prod_advance : Variant.prod.advance = true := rfl

theorem le_hOf (h : Len) (ext : Nat) : ext ≤ hOf h ext := by
  cases h <;> simp [hOf] <;> omega

/-- The core lemma: every box the engine lays out satisfies `BoxOK`. -/
theorem layBox_ok : ∀ (n : Nat) (b : Box) (cx cw cur pend : Nat),
    BoxOK cx cw cur (layBox n b cx cw cur pend)
  | 0, b, cx, cw, cur, pend => by
    refine ⟨?_, Nat.le_refl _, ?_, ?_, ?_⟩
    · simp [layBox, layBoxV, InBand, LBox.border]
    · exact Contained.mk _ _ _ _ (by simp) (by simp)
    · exact NoOverlap.mk _ _ _ _ (by simp [Stacked]) (by simp)
    · exact LinesOK.mk _ _ _ _ (by simp [Kind.isLine]) (by simp)
  | n+1, .blk s kids, cx, cw, cur, pend => by
    have ih : ∀ b cx cw cur pend, BoxOK cx cw cur (layBoxV .prod n b cx cw cur pend) :=
      fun b cx cw cur pend => layBox_ok n b cx cw cur pend
    have L := layList_ok (layBoxV .prod n) ih
      (cx + min (hgeom s cw).1 cw + min (s.bl.used + s.pl.res cw 0) (min (hgeom s cw).2 (cw - min (hgeom s cw).1 cw)))
      (min (hgeom s cw).2 (cw - min (hgeom s cw).1 cw) - (s.bl.used + s.pl.res cw 0) - (s.pr.res cw 0 + s.br.used))
      kids (cur + max pend (s.mt.res cw 0) + (s.bt.used + s.pt.res cw 0)) 0
    obtain ⟨L1, L2, L3⟩ := L
    have hh := le_hOf s.h
      ((layList (layBoxV .prod n)
        (cx + min (hgeom s cw).1 cw + min (s.bl.used + s.pl.res cw 0) (min (hgeom s cw).2 (cw - min (hgeom s cw).1 cw)))
        (min (hgeom s cw).2 (cw - min (hgeom s cw).1 cw) - (s.bl.used + s.pl.res cw 0) - (s.pr.res cw 0 + s.br.used))
        kids (cur + max pend (s.mt.res cw 0) + (s.bt.used + s.pt.res cw 0)) 0).2.1 +
       (layList (layBoxV .prod n)
        (cx + min (hgeom s cw).1 cw + min (s.bl.used + s.pl.res cw 0) (min (hgeom s cw).2 (cw - min (hgeom s cw).1 cw)))
        (min (hgeom s cw).2 (cw - min (hgeom s cw).1 cw) - (s.bl.used + s.pl.res cw 0) - (s.pr.res cw 0 + s.br.used))
        kids (cur + max pend (s.mt.res cw 0) + (s.bt.used + s.pt.res cw 0)) 0).2.2 -
       (cur + max pend (s.mt.res cw 0) + (s.bt.used + s.pt.res cw 0)))
    simp only [layBox, layBoxV, Variant.prod_clamp, Variant.prod_advance, ite_true]
    unfold BoxOK
    (try dsimp only)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold InBand; simp only [LBox.border_node]; (try dsimp only); omega
    · omega
    · refine Contained.mk _ _ _ _ ?_ ?_
      · intro x hx
        have := (L1 x hx).1
        unfold InBand at this; unfold Rect.inside; (try dsimp only); omega
      · intro x hx; exact (L1 x hx).2.1
    · refine NoOverlap.mk _ _ _ _ (fun _ => L3) ?_
      intro x hx; exact (L1 x hx).2.2.1
    · refine LinesOK.mk _ _ _ _ (by simp [Kind.isLine]) ?_
      intro x hx; exact (L1 x hx).2.2.2
  | n+1, .inl p atoms, cx, cw, cur, pend => by
    obtain ⟨P1, P2, P3⟩ := placeLines_ok cx cw (p.ti.res cw 0) p.ta
      (breakLines p.sa p.sd (cw - p.ti.res cw 0) cw atoms { a := p.sa, d := p.sd, first := p.first }) (cur + pend)
    simp only [layBox, layBoxV]
    unfold BoxOK
    (try dsimp only)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold InBand; simp only [LBox.border_node]; (try dsimp only); omega
    · omega
    · refine Contained.mk _ _ _ _ ?_ ?_
      · intro x hx
        exact (P2 x hx).1.inside P1
      · intro x hx; exact (P2 x hx).2.1
    · refine NoOverlap.mk _ _ _ _ (fun _ => P3) ?_
      intro x hx; exact (P2 x hx).2.2.1
    · refine LinesOK.mk _ _ _ _ (by simp [Kind.isLine]) ?_
      intro x hx; exact (P2 x hx).2.2.2

/-- **Containment.** In every box tree the engine lays out, every child's border box lies
inside its parent's content box, at every level. -/
theorem layout_contained (n : Nat) (b : Box) (cx cw cur pend : Nat) :
    Contained (layBox n b cx cw cur pend).1 :=
  (layBox_ok n b cx cw cur pend).2.2.1

/-- **No overlap.** The children of every element box and anonymous block are stacked:
bottom(a) ≤ top(b) for every earlier sibling a and later sibling b, at every level. -/
theorem layout_noOverlap (n : Nat) (b : Box) (cx cw cur pend : Nat) :
    NoOverlap (layBox n b cx cw cur pend).1 :=
  (layBox_ok n b cx cw cur pend).2.2.2.1

/-- The root box lies inside the initial containing block's column [0, vw]. -/
theorem layoutRoot_inViewportColumn (vw : Nat) (b : Box) :
    (layoutRoot vw b).1.border.x + (layoutRoot vw b).1.border.w ≤ vw := by
  have := (layBox_ok (b.depth + 1) b 0 vw 0 0).1
  unfold InBand at this
  simp only [layoutRoot]
  omega

theorem layoutRoot_contained (vw : Nat) (b : Box) : Contained (layoutRoot vw b).1 :=
  layout_contained _ _ _ _ _ _

theorem layoutRoot_noOverlap (vw : Nat) (b : Box) : NoOverlap (layoutRoot vw b).1 :=
  layout_noOverlap _ _ _ _ _ _

/-! ## Negative controls -/

theorem Contained.top {t : LBox} (h : Contained t) : ∀ x ∈ t.kids, x.border.inside t.content := by
  cases h with
  | mk k b c kids hin _ => exact hin

theorem NoOverlap.top {t : LBox} (h : NoOverlap t) (hk : t.kind.blockish = true) : Stacked t.kids := by
  cases h with
  | mk k b c kids hst _ => exact hst hk

instance (l : List LBox) : Decidable (Stacked l) := by unfold Stacked; infer_instance

/-- A 100 px wide block holding a 200 px wide block. -/
def exWide : Box :=
  .blk { disp := .block, w := .px 100 } [.blk { disp := .block, w := .px 200 } []]

/-- A block holding two 10 px tall blocks. -/
def exTwo : Box :=
  .blk { disp := .block } [.blk { disp := .block, h := .px 10 } [], .blk { disp := .block, h := .px 10 } []]

/-- The engine keeps the wide child inside (sanity check on the same input). -/
theorem prod_wide_ok : ∀ x ∈ (layBox 3 exWide 0 800 0 0).1.kids,
    x.border.inside (layBox 3 exWide 0 800 0 0).1.content := by decide

/-- **Negative control (containment).** Without clamping (CSS-faithful overflow) the 200 px
child sticks out of its 100 px parent: the containment property is false for that variant. -/
theorem noclamp_violates : ¬ Contained (layBoxV ⟨false, true, true⟩ 3 exWide 0 800 0 0).1 := by
  intro h
  have := Contained.top h
  revert this
  decide

/-- **Negative control (no overlap).** If the cursor is not moved below a box, the second
block is placed on top of the first: the no-overlap property is false for that variant. -/
theorem noadvance_violates : ¬ NoOverlap (layBoxV ⟨true, false, true⟩ 3 exTwo 0 800 0 0).1 := by
  intro h
  have := NoOverlap.top h rfl
  revert this
  decide

theorem prod_two_ok : Stacked (layBox 3 exTwo 0 800 0 0).1.kids := by decide

end Layout

/-! ## B3: every glyph bitmap lies inside its line box -/

namespace Layout

mutual
/-- All line boxes of a laid-out tree, in tree order. Structural. -/
def lines : LBox → List LBox
  | .node .line b c kids => .node .line b c kids :: linesL kids
  | .node (.elem _) _ _ kids => linesL kids
  | .node .anon _ _ kids => linesL kids
  | .node (.glyph _) _ _ kids => linesL kids
  | .node (.ink _) _ _ kids => linesL kids
def linesL : List LBox → List LBox
  | [] => []
  | k :: ks => lines k ++ linesL ks
end

mutual
/-- All ink rectangles (scaled pixel runs of glyph bitmaps) in a laid-out tree. Structural. -/
def inks : LBox → List Rect
  | .node (.ink _) b _ kids => b :: inksL kids
  | .node (.elem _) _ _ kids => inksL kids
  | .node .anon _ _ kids => inksL kids
  | .node .line _ _ kids => inksL kids
  | .node (.glyph _) _ _ kids => inksL kids
def inksL : List LBox → List Rect
  | [] => []
  | k :: ks => inks k ++ inksL ks
end

mutual
theorem lines_ok : ∀ (t : LBox), LinesOK t → ∀ l ∈ lines t, LinesOK l ∧ l.kind.isLine = true
  | .node k b c kids, h, l, hl => by
    have hrec : ∀ x ∈ kids, LinesOK x := by cases h with | mk _ _ _ _ _ hr => exact hr
    have hL : ∀ l ∈ linesL kids, LinesOK l ∧ l.kind.isLine = true := linesL_ok kids hrec
    cases k with
    | line =>
      simp only [lines, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨h, rfl⟩
      · exact hL l hl
    | elem s => simp only [lines] at hl; exact hL l hl
    | anon => simp only [lines] at hl; exact hL l hl
    | glyph col => simp only [lines] at hl; exact hL l hl
    | ink col => simp only [lines] at hl; exact hL l hl
theorem linesL_ok : ∀ (ks : List LBox), (∀ x ∈ ks, LinesOK x) →
    ∀ l ∈ linesL ks, LinesOK l ∧ l.kind.isLine = true
  | [], _, l, hl => by simp [linesL] at hl
  | k :: ks, h, l, hl => by
    simp only [linesL, List.mem_append] at hl
    rcases hl with hl | hl
    · exact lines_ok k (h k (by simp)) l hl
    · exact linesL_ok ks (fun x hx => h x (by simp [hx])) l hl
end

/-- The ink rectangles under a list of glyph cells (each `GlyphOK`) are the ink rectangles of
some cell, hence inside that cell. -/
theorem inksL_glyphs (ks : List LBox) (h : ∀ g ∈ ks, GlyphOK g) :
    ∀ r ∈ inksL ks, ∃ g ∈ ks, r.inside g.border := by
  induction ks with
  | nil => intro r hr; simp [inksL] at hr
  | cons k ks ih =>
    intro r hr
    simp only [inksL, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨col, cell, is, rfl, hi⟩ := h k (by simp)
      refine ⟨_, List.mem_cons_self .., ?_⟩
      simp only [inks] at hr
      -- inks of the cell = inks of its ink leaves
      have : ∀ is' : List LBox, (∀ i ∈ is', ∃ c r, i = .node (.ink c) r r [] ∧ r.inside cell) →
          ∀ r ∈ inksL is', r.inside cell := by
        intro is' hi'
        induction is' with
        | nil => intro r hr; simp [inksL] at hr
        | cons i is'' ih2 =>
          intro r hr
          simp only [inksL, List.mem_append] at hr
          rcases hr with hr | hr
          · obtain ⟨c, r', rfl, hr'⟩ := hi' i (by simp)
            simp [inks, inksL] at hr
            subst hr; exact hr'
          · exact ih2 (fun x hx => hi' x (by simp [hx])) r hr
      exact this is hi r hr
    · obtain ⟨g, hg, hr⟩ := ih (fun g hg => h g (by simp [hg])) r hr
      exact ⟨g, by simp [hg], hr⟩

/-- In a tree where `LinesOK` holds, every ink rectangle under every line box lies inside
that line box, and so does every glyph cell. -/
theorem linesOK_glyphs_inside (t : LBox) (h : LinesOK t) :
    ∀ l ∈ lines t, (∀ g ∈ l.kids, g.border.inside l.border) ∧ ∀ r ∈ inks l, r.inside l.border := by
  intro l hl
  obtain ⟨hok, hline⟩ := lines_ok t h l hl
  cases hok with
  | mk k b c kids hlk _ =>
    cases k with
    | line =>
      obtain ⟨_, hg⟩ := hlk rfl
      refine ⟨fun g hgk => (hg g hgk).2, ?_⟩
      intro r hr
      simp only [inks] at hr
      obtain ⟨g, hgk, hrg⟩ := inksL_glyphs kids (fun g hgk => (hg g hgk).1) r hr
      exact inside_trans hrg (hg g hgk).2
    | elem s => simp [LBox.kind, Kind.isLine] at hline
    | anon => simp [LBox.kind, Kind.isLine] at hline
    | glyph col => simp [LBox.kind, Kind.isLine] at hline
    | ink col => simp [LBox.kind, Kind.isLine] at hline

/-- **Glyph bitmaps lie inside their line box.** For every box the engine lays out, at any
depth: every glyph cell placed on a line box, and every ink rectangle of every glyph bitmap
(each set-pixel run, scaled to the font size) under that line box, lies inside the line box
(edges may touch). -/
theorem glyphs_inside_line_boxes (n : Nat) (b : Box) (cx cw cur pend : Nat) :
    ∀ l ∈ lines (layBox n b cx cw cur pend).1,
      (∀ g ∈ l.kids, g.border.inside l.border) ∧ ∀ r ∈ inks l, r.inside l.border :=
  linesOK_glyphs_inside _ (layBox_ok n b cx cw cur pend).2.2.2.2

theorem layoutRoot_glyphs_inside_line_boxes (vw : Nat) (b : Box) :
    ∀ l ∈ lines (layoutRoot vw b).1,
      (∀ g ∈ l.kids, g.border.inside l.border) ∧ ∀ r ∈ inks l, r.inside l.border :=
  glyphs_inside_line_boxes _ _ _ _ _ _

/-! ## B3 negative controls -/

/-- A 10 px wide anonymous block holding one word of three Ahem squares at 10 px: the word is
30 px wide, so only the first glyph fits its line box. -/
def exLong : Box :=
  .inl { sa := 8, sd := 2, ti := .px 0, ta := .left, first := true }
    [.word [Font.ahemFull, Font.ahemFull, Font.ahemFull] { fs := 10, ps := 5, asc := 4, lh := 10, ls := 0 } 0 0]

/-- The engine on that input: the property holds (one glyph placed, two clipped). -/
theorem prod_long_ok : ∀ l ∈ lines (layBox 2 exLong 0 10 0 0).1, ∀ r ∈ inks l, r.inside l.border := by
  decide

/-- **Negative control (glyphs in line box).** Without the fit check (CSS-faithful text
overflow) the second and third glyphs stick out of the 10 px line box: the property is false
for that variant. -/
theorem noguard_violates :
    ¬ ∀ l ∈ lines (layBoxV ⟨true, true, false⟩ 2 exLong 0 10 0 0).1, ∀ r ∈ inks l, r.inside l.border := by
  decide

end Layout
