module CRC32.Lemmas
(* VP-F3: the table identity behind every table-driven CRC-32 (zlib's crc32_z inner loop):
     steps 8 (c ^ b) == T[(c ^ b) & 0xFF] ^ (c >> 8)      where T[i] = steps 8 i, b a byte.
   Route: the bit step is rewritten branch-free on uint_t 32 (`stepm`), and the 32-bit identity
   is discharged in Z3's bit-vector theory by FStar.Tactics.BV.bv_tac. Trusted: Z3 and the installed ulib
   (FStar.Tactics.Effect and the other ulib files it loads); see REPORT.md, Trust. *)

open FStar.UInt
open FStar.Tactics.V2
open FStar.Tactics.BV
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Cast = FStar.Int.Cast
open CRC32.Spec

(* constants as uint_t 32 (their range proved once here, not inside the tactic's goals) *)
noextract
let polym : uint_t 32 = assert_norm (pow2 32 == 0x100000000); 0xEDB88320
noextract
let m255 : uint_t 32 = assert_norm (pow2 32 == 0x100000000); 255

(* the branch-free bit step on naturals below 2^32: mask = 0 - (c & 1) is all ones or zero *)
noextract
let stepm (c: uint_t 32) : uint_t 32 =
  logxor #32 (shift_right #32 c 1) (logand #32 polym (sub_mod #32 0 (logand #32 c 1)))

noextract
let step8m (c: uint_t 32) : uint_t 32 =
  stepm (stepm (stepm (stepm (stepm (stepm (stepm (stepm c)))))))

let stepm_ok (c: U32.t) : Lemma (U32.v (step c) == stepm (U32.v c)) =
  let x = U32.v c in
  logand_mask #32 x 1;
  assert_norm (pow2 1 == 2);
  assert_norm (pow2 32 == 0x100000000);
  if x % 2 = 1 then begin
    assert (sub_mod #32 0 1 == 0xFFFFFFFF);
    logand_lemma_2 #32 polym;
    assert_norm (ones 32 == 0xFFFFFFFF)
  end else begin
    assert (sub_mod #32 0 0 == 0);
    logand_lemma_1 #32 polym;
    logxor_lemma_1 #32 (shift_right #32 x 1)
  end

let steps8_ok (c: U32.t) : Lemma (U32.v (steps 8 c) == step8m (U32.v c)) =
  let s0 = c in
  let s1 = step s0 in let s2 = step s1 in let s3 = step s2 in let s4 = step s3 in
  let s5 = step s4 in let s6 = step s5 in let s7 = step s6 in let s8 = step s7 in
  assert_norm (steps 8 c == step (step (step (step (step (step (step (step c))))))));
  stepm_ok s0; stepm_ok s1; stepm_ok s2; stepm_ok s3;
  stepm_ok s4; stepm_ok s5; stepm_ok s6; stepm_ok s7

(* the 32-bit identity, in bit-vector theory *)
let table_identity_m (x: uint_t 32)
  : Lemma (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 8))
  = assert (step8m x == logxor #32 (step8m (logand #32 x m255)) (shift_right #32 x 8))
      by (norm [delta_only [`%step8m; `%stepm]]; bv_tac ())

(* the table identity on machine words: one byte through the bit-step spec equals one table lookup *)
let upd_table (c: U32.t) (b: U8.t)
  : Lemma (let x = U32.logxor c (Cast.uint8_to_uint32 b) in
           U32.v (U32.logand x 0xFFul) < 256 /\
           upd c b == U32.logxor (steps 8 (U32.logand x 0xFFul)) (U32.shift_right c 8ul))
  = let b32 = Cast.uint8_to_uint32 b in
    let x = U32.logxor c b32 in
    assert_norm (pow2 8 == 256);
    assert_norm (m255 == 255);
    logand_mask #32 (U32.v x) 8;
    steps8_ok x;
    steps8_ok (U32.logand x 0xFFul);
    table_identity_m (U32.v x);
    shift_right_logxor_lemma #32 (U32.v c) (U32.v b32) 8;
    shift_right_value_lemma #32 (U32.v b32) 8;
    assert (U32.v b32 == U8.v b /\ U32.v b32 < 256);
    FStar.Math.Lemmas.small_div (U32.v b32) 256;
    assert (shift_right #32 (U32.v b32) 8 == 0);
    logxor_lemma_1 #32 (shift_right #32 (U32.v c) 8);
    assert (U32.v (U32.shift_right x 8ul) == U32.v (U32.shift_right c 8ul));
    U32.v_inj (upd c b) (U32.logxor (steps 8 (U32.logand x 0xFFul)) (U32.shift_right c 8ul))
