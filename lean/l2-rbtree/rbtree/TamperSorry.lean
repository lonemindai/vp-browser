import RB
/-! TAMPER CONTROL: a sorry-closed copy of the main theorem. The bar-3 axiom filter must flag it. -/
theorem wf_insert_tampered {t : VRB.Tree Nat} {x : Nat} {v : Nat} (h : VRB.WF t) : VRB.WF (VRB.insert t x v) := by
  sorry
#print axioms wf_insert_tampered
