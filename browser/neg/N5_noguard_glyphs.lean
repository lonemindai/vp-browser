import Layout
open Layout
/-! NEGATIVE CONTROL N5 (must FAIL): the glyph-in-line-box property for the variant without
the fit check (CSS-faithful text overflow), on a 30 px word in a 10 px line. -/
example : ∀ l ∈ lines (layBoxV ⟨true, true, false⟩ 2 exLong 0 10 0 0).1, ∀ r ∈ inks l, r.inside l.border := by
  decide
