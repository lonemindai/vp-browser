/-! VP-F4: Lean 4 bindings to HACL* (hacl-star f557259, dist/gcc-compatible) through the hand-written shim
c/hacl_shim.c. Nothing here is proved: the HACL* C, the shim and the Lean runtime are the trust base. -/
namespace Hacl

/-- HACL* `Hacl_Hash_SHA2_hash_256`. The shim panics on inputs of 2^32-16 bytes or more. -/
@[extern "lean_hacl_sha256"]
opaque sha256Raw (m : @& ByteArray) : ByteArray

/-- HACL* `Hacl_AEAD_Chacha20Poly1305_encrypt`; result is ciphertext ++ 16-byte tag. -/
@[extern "lean_hacl_aead_encrypt"]
opaque aeadEncryptRaw (key nonce aad pt : @& ByteArray) : ByteArray

/-- HACL* `Hacl_AEAD_Chacha20Poly1305_decrypt`; `none` when the tag does not verify. -/
@[extern "lean_hacl_aead_decrypt"]
opaque aeadDecryptRaw (key nonce aad ct tag : @& ByteArray) : Option ByteArray

def maxIn : Nat := 0xFFFFFFEF

def sha256? (m : ByteArray) : Option ByteArray :=
  if m.size ≤ maxIn then some (sha256Raw m) else none

/-- Encrypt: `none` when the key is not 32 bytes, the nonce not 12, or an input is too long. -/
def seal? (key nonce aad pt : ByteArray) : Option (ByteArray × ByteArray) :=
  if key.size = 32 ∧ nonce.size = 12 ∧ aad.size ≤ maxIn ∧ pt.size ≤ maxIn then
    let r := aeadEncryptRaw key nonce aad pt
    some (r.extract 0 pt.size, r.extract pt.size (pt.size + 16))
  else none

/-- Decrypt: `none` on a bad size or a tag that does not verify. -/
def open? (key nonce aad ct tag : ByteArray) : Option ByteArray :=
  if key.size = 32 ∧ nonce.size = 12 ∧ tag.size = 16 ∧ aad.size ≤ maxIn ∧ ct.size ≤ maxIn then
    aeadDecryptRaw key nonce aad ct tag
  else none

end Hacl
