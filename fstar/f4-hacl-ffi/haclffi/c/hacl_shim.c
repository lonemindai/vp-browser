/* Lean <-> HACL* shim (TRUSTED, hand-written, not verified). VP-F4.
   Converts Lean ByteArrays to (uint8_t*, uint32_t), checks HACL*'s size preconditions,
   allocates the output ByteArray, and calls the HACL* verified C (hacl-star f557259 dist/gcc-compatible).
   A precondition violation panics before HACL* runs; the Lean wrappers check the same conditions first. */
#include <lean/lean.h>
#include <stdint.h>
#include "Hacl_Hash_SHA2.h"
#include "Hacl_AEAD_Chacha20Poly1305.h"

#define MAX_IN 0xFFFFFFEFu /* uint32_t lengths; AEAD output len + 16 must also fit */

static inline uint8_t *p(b_lean_obj_arg b) { return lean_sarray_cptr(b); }

/* @[extern "lean_hacl_sha256"] opaque sha256Raw (m : @& ByteArray) : ByteArray */
LEAN_EXPORT lean_obj_res lean_hacl_sha256(b_lean_obj_arg m) {
  size_t n = lean_sarray_size(m);
  if (n > MAX_IN) lean_internal_panic("lean_hacl_sha256: input longer than 2^32-17 bytes");
  lean_object *out = lean_alloc_sarray(1, 32, 32);
  Hacl_Hash_SHA2_hash_256(p(out), p(m), (uint32_t)n);
  return out;
}

static void aead_check(b_lean_obj_arg key, b_lean_obj_arg nonce, b_lean_obj_arg aad, b_lean_obj_arg msg) {
  if (lean_sarray_size(key) != 32) lean_internal_panic("lean_hacl_aead: key must be 32 bytes");
  if (lean_sarray_size(nonce) != 12) lean_internal_panic("lean_hacl_aead: nonce must be 12 bytes");
  if (lean_sarray_size(aad) > MAX_IN || lean_sarray_size(msg) > MAX_IN) lean_internal_panic("lean_hacl_aead: input too long");
}

/* @[extern "lean_hacl_aead_encrypt"] opaque aeadEncryptRaw (key nonce aad pt : @& ByteArray) : ByteArray
   Returns ciphertext ++ tag (pt.size + 16 bytes). */
LEAN_EXPORT lean_obj_res lean_hacl_aead_encrypt(b_lean_obj_arg key, b_lean_obj_arg nonce, b_lean_obj_arg aad, b_lean_obj_arg pt) {
  aead_check(key, nonce, aad, pt);
  uint32_t n = (uint32_t)lean_sarray_size(pt);
  lean_object *out = lean_alloc_sarray(1, (size_t)n + 16, (size_t)n + 16);
  Hacl_AEAD_Chacha20Poly1305_encrypt(p(out), p(out) + n, p(pt), n, p(aad), (uint32_t)lean_sarray_size(aad), p(key), p(nonce));
  return out;
}

/* @[extern "lean_hacl_aead_decrypt"] opaque aeadDecryptRaw (key nonce aad ct tag : @& ByteArray) : Option ByteArray
   none when HACL* rejects the tag (return code 1); the plaintext buffer is then freed, never returned. */
LEAN_EXPORT lean_obj_res lean_hacl_aead_decrypt(b_lean_obj_arg key, b_lean_obj_arg nonce, b_lean_obj_arg aad, b_lean_obj_arg ct, b_lean_obj_arg tag) {
  aead_check(key, nonce, aad, ct);
  if (lean_sarray_size(tag) != 16) lean_internal_panic("lean_hacl_aead_decrypt: tag must be 16 bytes");
  uint32_t n = (uint32_t)lean_sarray_size(ct);
  lean_object *out = lean_alloc_sarray(1, n, n);
  uint32_t rc = Hacl_AEAD_Chacha20Poly1305_decrypt(p(out), p(ct), n, p(aad), (uint32_t)lean_sarray_size(aad), p(key), p(nonce), p(tag));
  if (rc != 0) { lean_dec_ref(out); return lean_box(0); }
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, out);
  return some;
}
