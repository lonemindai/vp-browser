import Utf8
/-! VP-X1 axiom report. `Utf8.validateRaw` is the FFI binding (opaque, implemented in C): Lean proves nothing
about it. Everything in Utf8.Spec and Utf8.Model is proved or defined with the standard three axioms at most. -/
#print axioms Utf8.Spec.valid_from
#print axioms Utf8.Spec.valid
#print axioms Utf8.Model.step
#print axioms Utf8.Model.run
#print axioms Utf8.Model.dfaValid
#print axioms Utf8.Model.acc
#print axioms Utf8.Model.step_le
#print axioms Utf8.Model.valid_from_end
#print axioms Utf8.Model.end_lemma
#print axioms Utf8.Model.step_lemma
#print axioms Utf8.Model.run_acc
#print axioms Utf8.Model.dfaValid_eq_valid
#print axioms Utf8.validateRaw
#print axioms Utf8.validate?
