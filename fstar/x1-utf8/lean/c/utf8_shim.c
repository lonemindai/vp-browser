/* VP-X1 Lean <-> Low* shim (TRUSTED, hand-written, not verified).
   Passes a Lean ByteArray to the extracted Utf8_Low_validate(uint8_t *buf, uint32_t len) and
   discharges its F* precondition (B.live buf /\ B.length buf == len) by construction:
   the ByteArray payload is a live contiguous block of lean_sarray_size(b) bytes, and the size
   is checked to fit in uint32_t; on a larger array it panics instead of calling the verified code. */
#include <lean/lean.h>
#include <stdint.h>
#include "Utf8_Low.h"

/* @[extern "lean_utf8_validate"] opaque validateRaw (b : @& ByteArray) : Bool */
uint8_t lean_utf8_validate(b_lean_obj_arg b) {
  size_t n = lean_sarray_size(b);
  if (n > UINT32_MAX) {
    lean_internal_panic("lean_utf8_validate: ByteArray longer than 2^32-1 bytes violates the uint32 length");
  }
  return Utf8_Low_validate(lean_sarray_cptr(b), (uint32_t)n) ? 1 : 0;
}
