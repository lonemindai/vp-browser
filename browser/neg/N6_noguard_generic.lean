import Layout
open Layout
/-! NEGATIVE CONTROL N6 (must FAIL): reuse the glyph theorem for the no-fit-check variant, all
inputs. The kernel must refuse: the theorem is about `Variant.prod` only. -/
theorem bad (n : Nat) (b : Box) (cx cw cur pend : Nat) :
    ∀ l ∈ lines (layBoxV ⟨true, true, false⟩ n b cx cw cur pend).1,
      (∀ g ∈ l.kids, g.border.inside l.border) ∧ ∀ r ∈ inks l, r.inside l.border :=
  glyphs_inside_line_boxes n b cx cw cur pend
