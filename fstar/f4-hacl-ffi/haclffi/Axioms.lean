import Hacl
import Sha256
/-! VP-F4 axiom report. Nothing about HACL* is proved in Lean; the Hacl.* rows show what the bindings rest on. -/
#print axioms Hacl.sha256Raw
#print axioms Hacl.aeadEncryptRaw
#print axioms Hacl.aeadDecryptRaw
#print axioms Hacl.sha256?
#print axioms Hacl.seal?
#print axioms Hacl.open?
#print axioms Sha256.hashBytes
#print axioms Sha256.be64_length
#print axioms Sha256.padding_length
#print axioms Sha256.zeroCount_lt
#print axioms Sha256.padding_aligned
#print axioms Sha256.pad_length_mod64
#print axioms Sha256.pad_length_bounds
#print axioms Sha256.pad_length_minimal
#print axioms Sha256.pad_prefix
#print axioms Sha256.pad_suffix
#print axioms Sha256.padding_mod
#print axioms Sha256.pad_split
#print axioms Sha256.finalBlocks_size_mod64
