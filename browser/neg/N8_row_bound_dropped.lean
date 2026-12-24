import Layout
open Layout
/-! NEGATIVE CONTROL N8 (must FAIL): the pixel-placement lemma `inkRect_inside` without its row
bound `i < ps`. Row 5 of a 5-row design grid at 10 px lands at y = 10..12, below a 10 px cell. -/
example : (inkRect ⟨10, 5, 4, 10, 0⟩ ⟨0, 0, 10, 10⟩ 5 0 5).inside ⟨0, 0, 10, 10⟩ := by decide
