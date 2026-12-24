import Sha256.Padding
/-! Tamper control: a padding claim closed with `sorry`. The bar-2 axiom filter must flag it. -/
theorem tamper_pad (m : List UInt8) : (Sha256.pad m).length % 64 = 0 := by sorry
#print axioms tamper_pad
