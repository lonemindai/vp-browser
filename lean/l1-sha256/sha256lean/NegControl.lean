import Sha256.Padding
/-! Negative control (must FAIL to elaborate): with one zero byte too few, a proof of the same kind
(simp, unfold, omega) must not prove alignment. If this file ever compiles, the bar-2 harness reports FAIL. -/
namespace Sha256
def badPadding (n t : Nat) : List UInt8 :=
  0x80 :: (List.replicate (zeroCount n - 1) 0 ++ be64 (8 * t))
theorem bad_aligned (n t : Nat) : (n + (badPadding n t).length) % 64 = 0 := by
  simp [badPadding, be64_length]; unfold zeroCount; omega
end Sha256
