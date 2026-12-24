import Layout
open Layout
/-! POSITIVE CONTROL P0 (must PASS): the same harness on the true statements. -/
example : ∀ l ∈ lines (layBox 2 exLong 0 10 0 0).1, ∀ r ∈ inks l, r.inside l.border := by decide
def exP : Box :=
  .inl { sa := 8, sd := 2, ti := .px 0, ta := .left, first := true }
    [.word [Font.ahemDesc] { fs := 10, ps := 5, asc := 4, lh := 10, ls := 0 } 0 0]
example : ∀ l ∈ lines (layBox 2 exP 0 100 0 0).1, ∀ r ∈ inks l, r.inside l.border := by decide
example : (inkRect ⟨10, 5, 4, 10, 0⟩ ⟨0, 0, 10, 10⟩ 4 0 5).inside ⟨0, 0, 10, 10⟩ := by decide
theorem good (n : Nat) (b : Box) (cx cw cur pend : Nat) :
    ∀ l ∈ lines (layBoxV Variant.prod n b cx cw cur pend).1,
      (∀ g ∈ l.kids, g.border.inside l.border) ∧ ∀ r ∈ inks l, r.inside l.border :=
  glyphs_inside_line_boxes n b cx cw cur pend
