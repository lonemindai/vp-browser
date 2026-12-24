module CRC32.Lemmas
(* VP-F3: interface of the table identity. The proof (CRC32.Lemmas.fst) uses FStar.Tactics.BV; clients
   (CRC32.Low) see only this statement, so extraction does not re-process the bv_tac proof. Low still
   depends on FStar.Tactics.Effect through LowStar (see REPORT.md, Trust). *)
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Cast = FStar.Int.Cast
open CRC32.Spec

(* one byte through the bit-step spec equals one table lookup:
     upd c b == T[(c ^ b) & 0xFF] ^ (c >> 8),   T[i] = steps 8 i *)
val upd_table (c: U32.t) (b: U8.t)
  : Lemma (let x = U32.logxor c (Cast.uint8_to_uint32 b) in
           U32.v (U32.logand x 0xFFul) < 256 /\
           upd c b == U32.logxor (steps 8 (U32.logand x 0xFFul)) (U32.shift_right c 8ul))
