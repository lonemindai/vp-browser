import Utf8.Spec
/-! VP-X1: the binding. `validateRaw` is the KaRaMeL-extracted Low* `Utf8.Low.validate`, reached through
c/utf8_shim.c. Lean sees it as an opaque function: nothing about it is proved on the Lean side; its
agreement with `Utf8.Spec.valid` is proved in F* (for the C's source) and tested here (Main.lean). -/
namespace Utf8

/-- Extracted Low* `validate buf len`. F* proves `r == Utf8.Spec.valid (contents)`. The shim panics on
arrays of 2^32 bytes or more (the C takes a uint32 length). -/
@[extern "lean_utf8_validate"]
opaque validateRaw (b : @& ByteArray) : Bool

/-- Total wrapper: `none` when the array does not fit the C's uint32 length. -/
def validate? (b : ByteArray) : Option Bool :=
  if b.size ≤ 0xFFFFFFFF then some (validateRaw b) else none

end Utf8
