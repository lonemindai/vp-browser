import Layout
open Layout
/-! NEGATIVE CONTROL N7 (must FAIL): a stronger, false property: every ink rectangle lies
above the baseline (inside the line box minus its descent). Ahem 'p' is the descent block, so
its ink lies below the baseline. -/
def exP : Box :=
  .inl { sa := 8, sd := 2, ti := .px 0, ta := .left, first := true }
    [.word [Font.ahemDesc] { fs := 10, ps := 5, asc := 4, lh := 10, ls := 0 } 0 0]
example : ∀ l ∈ lines (layBox 2 exP 0 100 0 0).1, ∀ r ∈ inks l, r.y + r.h ≤ l.border.y + 8 := by
  decide
