import Http
/-! TAMPER: a `sorry` must show up as `sorryAx` in `#print axioms` (shows the axiom check is live). -/
theorem tampered : ∀ m : Http.Message, Http.parse (Http.print m) = .ok m := by sorry
#print axioms tampered
