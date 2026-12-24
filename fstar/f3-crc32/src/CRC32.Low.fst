module CRC32.Low
(* VP-F3 bar 1: CRC-32 in Low*, table-driven as zlib's byte loop.
   - crc32_init_table t : fills a caller's 256-word buffer with T[i] = steps 8 i (the spec's 8 bit steps).
   - crc32_update t crc buf len : zlib's crc32(crc, buf, len); proved equal to the pure spec
     CRC32.Spec.crc32_z crc (contents of buf), modifies nothing the caller can see (B.loc_none).
   - crc32 buf len : one-shot; builds the table in its own stack frame, = CRC32.Spec.crc32 (contents).
   Memory safety: every read and write is in bounds and live (F* checks each buffer access against
   the buffer's length and liveness), and the modifies clauses bound what may change. *)

open FStar.HyperStack.ST
module ST = FStar.HyperStack.ST
module HS = FStar.HyperStack
module B = LowStar.Buffer
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Seq = FStar.Seq
module Cast = FStar.Int.Cast
open LowStar.BufferOps
open CRC32.Spec
open CRC32.Lemmas

(* the table is correct in memory h *)
noextract
let table_ok (h: HS.mem) (t: B.buffer U32.t) : GTot Type0 =
  B.length t == 256 /\
  (forall (i: nat{i < 256}). Seq.index (B.as_seq h t) i == steps 8 (U32.uint_to_t i))

(* extractable bit step and 8 steps, each equal to the spec by construction; the 8 steps are
   let-bound one after another (nesting the expression would copy it into both branches 8 times) *)
let step_l (c: U32.t) : r:U32.t{r == step c} =
  if U32.logand c 1ul = 1ul then U32.logxor (U32.shift_right c 1ul) 0xEDB88320ul
  else U32.shift_right c 1ul

let steps8_l (c: U32.t) : r:U32.t{r == steps 8 c} =
  assert_norm (steps 8 c == step (step (step (step (step (step (step (step c))))))));
  let c1 = step_l c in let c2 = step_l c1 in let c3 = step_l c2 in let c4 = step_l c3 in
  let c5 = step_l c4 in let c6 = step_l c5 in let c7 = step_l c6 in step_l c7

(* the first i entries of s are the spec table *)
noextract
let prefix_ok (s: Seq.seq U32.t) (i: nat{i <= 256 /\ Seq.length s == 256}) : Type0 =
  forall (j: nat{j < i}). Seq.index s j == steps 8 (U32.uint_to_t j)

let prefix_snoc (s1: Seq.seq U32.t) (i: nat{i < 256 /\ Seq.length s1 == 256})
  : Lemma (requires prefix_ok s1 i)
          (ensures prefix_ok (Seq.upd s1 i (steps 8 (U32.uint_to_t i))) (i + 1))
  = let s2 = Seq.upd s1 i (steps 8 (U32.uint_to_t i)) in
    let aux (j: nat{j < i + 1}) : Lemma (Seq.index s2 j == steps 8 (U32.uint_to_t j)) =
      if j < i then assert (Seq.index s1 j == steps 8 (U32.uint_to_t j)) else ()
    in
    FStar.Classical.forall_intro aux

let crc32_init_table (t: B.buffer U32.t) : Stack unit
  (requires fun h -> B.live h t /\ B.length t == 256)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer t) h0 h1 /\ B.live h1 t /\ table_ok h1 t)
  = let h0 = ST.get () in
    let inv (h: HS.mem) (i: nat) : Type0 =
      B.live h t /\ B.modifies (B.loc_buffer t) h0 h /\ i <= 256 /\ prefix_ok (B.as_seq h t) i
    in
    let body (i: U32.t{0 <= U32.v i /\ U32.v i < 256})
      : Stack unit
        (requires fun h -> inv h (U32.v i))
        (ensures fun h1 _ h2 -> inv h1 (U32.v i) /\ inv h2 (U32.v i + 1))
      = let h1 = ST.get () in
        let e = steps8_l i in
        U32.vu_inv (U32.v i);
        prefix_snoc (B.as_seq h1 t) (U32.v i);
        t.(i) <- e
    in
    C.Loops.for 0ul 256ul inv body

(* one more byte on the right: the fold over a longer prefix *)
let fold_prefix (c: U32.t) (s: Seq.seq U8.t) (i: nat{i < Seq.length s})
  : Lemma (fold c (Seq.slice s 0 (i + 1)) == upd (fold c (Seq.slice s 0 i)) (Seq.index s i))
  = let p = Seq.slice s 0 (i + 1) in
    assert (Seq.equal (Seq.slice p 0 i) (Seq.slice s 0 i));
    assert (Seq.index p i == Seq.index s i)

let crc32_update (t: B.buffer U32.t) (crc: U32.t) (buf: B.buffer U8.t) (len: U32.t) : Stack U32.t
  (requires fun h -> B.live h t /\ B.live h buf /\ table_ok h t /\ B.length buf == U32.v len)
  (ensures fun h0 r h1 -> B.modifies B.loc_none h0 h1 /\ r == crc32_z crc (B.as_seq h0 buf))
  = let hin = ST.get () in
    push_frame ();
    let c0 = U32.logxor crc 0xFFFFFFFFul in
    let acc = B.alloca c0 1ul in
    let h0 = ST.get () in
    let s = Ghost.hide (B.as_seq hin buf) in
    let inv (h: HS.mem) (i: nat) : Type0 =
      B.live h t /\ B.live h buf /\ B.live h acc /\ B.modifies (B.loc_buffer acc) h0 h /\ i <= U32.v len /\
      B.as_seq h buf == Ghost.reveal s /\ B.as_seq h t == B.as_seq hin t /\
      Seq.index (B.as_seq h acc) 0 == fold c0 (Seq.slice (Ghost.reveal s) 0 i)
    in
    let body (i: U32.t{0 <= U32.v i /\ U32.v i < U32.v len})
      : Stack unit
        (requires fun h -> inv h (U32.v i))
        (ensures fun h1 _ h2 -> inv h1 (U32.v i) /\ inv h2 (U32.v i + 1))
      = let b = buf.(i) in
        let c = acc.(0ul) in
        upd_table c b;
        fold_prefix c0 (Ghost.reveal s) (U32.v i);
        let idx = U32.logand (U32.logxor c (Cast.uint8_to_uint32 b)) 0xFFul in
        let e = t.(idx) in
        acc.(0ul) <- U32.logxor e (U32.shift_right c 8ul)
    in
    assert (Seq.equal (Seq.slice (Ghost.reveal s) 0 0) Seq.empty);
    C.Loops.for 0ul len inv body;
    let r = acc.(0ul) in
    pop_frame ();
    assert (Seq.equal (Seq.slice (Ghost.reveal s) 0 (U32.v len)) (Ghost.reveal s));
    U32.logxor r 0xFFFFFFFFul

(* one-shot CRC-32 of buf[0..len): the table lives in this call's stack frame *)
let crc32 (buf: B.buffer U8.t) (len: U32.t) : Stack U32.t
  (requires fun h -> B.live h buf /\ B.length buf == U32.v len)
  (ensures fun h0 r h1 -> B.modifies B.loc_none h0 h1 /\ r == CRC32.Spec.crc32 (B.as_seq h0 buf))
  = push_frame ();
    let t = B.alloca 0ul 256ul in
    crc32_init_table t;
    let r = crc32_update t 0ul buf len in
    pop_frame ();
    r
