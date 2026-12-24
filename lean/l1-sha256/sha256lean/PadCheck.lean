import Sha256.Padding
open Sha256

#print axioms Sha256.pad_length_mod64
#print axioms Sha256.finalBlocks_size_mod64
#print axioms Sha256.pad_length_bounds
#print axioms Sha256.pad_length_minimal
#print axioms Sha256.pad_prefix
#print axioms Sha256.pad_suffix
#print axioms Sha256.pad_split
#print axioms Sha256.padding_mod
#print axioms Sha256.padding_aligned
#print axioms Sha256.be64_length
#print axioms Sha256.padding_length
#print axioms Sha256.zeroCount_lt

/-- spot check: the empty message pads to one block, 55 bytes to one, 56 bytes to two. -/
def main : IO Unit := do
  for n in [0, 1, 55, 56, 63, 64, 65, 119, 120, 1000] do
    let m := List.replicate n (0 : UInt8)
    IO.println s!"n={n} padded={(pad m).length} blocks={(pad m).length / 64} mod64={(pad m).length % 64}"
