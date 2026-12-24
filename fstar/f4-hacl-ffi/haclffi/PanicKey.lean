import Hacl

/-- Control C6 (shim guard): call the raw encrypt binding with a 31-byte key.
The shim must abort in C before HACL* runs; reaching the println is a failure. -/
def main : IO UInt32 := do
  let r := Hacl.aeadEncryptRaw (ByteArray.mk (Array.replicate 31 0)) (ByteArray.mk (Array.replicate 12 0)) .empty .empty
  IO.println s!"NOT STOPPED: returned {r.size} bytes"
  pure 1
