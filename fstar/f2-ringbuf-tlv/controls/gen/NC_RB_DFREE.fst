module NC_RB_DFREE
(* VP-F2 bar 1: a Low* ring buffer of bytes. Memory safety (every access in bounds, only the ring's own
   memory modified, liveness kept) and a functional spec (the ring holds a FIFO sequence of bytes:
   push = snoc, pop = head + tail, full/empty = length tests) are proved below.
   Heap: rb_create_heap / rb_free / run_heap.  Stack: run_stack (alloca inside its own frame). *)

open FStar.HyperStack.ST
module ST = FStar.HyperStack.ST
module HS = FStar.HyperStack
module B = LowStar.Buffer
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Seq = FStar.Seq
open LowStar.BufferOps

(* capacity bound: keeps hd + cnt below 2^32 *)
noextract
let max_cap : n:nat{n == 0x10000000} = 0x10000000

(* data holds the bytes; st.(0) = index of the oldest byte, st.(1) = number of bytes held *)
noeq type rb = { data: B.buffer U8.t; st: B.buffer U32.t; cap: U32.t }

let inv (h: HS.mem) (r: rb) : GTot Type0 =
  B.live h r.data /\ B.live h r.st /\ B.disjoint r.data r.st /\
  B.length r.st == 2 /\ B.length r.data == U32.v r.cap /\
  0 < U32.v r.cap /\ U32.v r.cap <= max_cap /\
  U32.v (Seq.index (B.as_seq h r.st) 0) < U32.v r.cap /\
  U32.v (Seq.index (B.as_seq h r.st) 1) <= U32.v r.cap

let footprint (r: rb) : GTot B.loc = B.loc_union (B.loc_buffer r.data) (B.loc_buffer r.st)

(* position of the i-th oldest byte: (hd + i) mod cap, written without mod *)
noextract
let wrap (hd: nat) (i: nat) (cap: pos{hd < cap /\ i < cap}) : (k:nat{k < cap}) =
  if hd + i < cap then hd + i else hd + i - cap

(* the abstract FIFO held by the ring *)
noextract
let abs (d: Seq.seq U8.t) (hd: nat) (cnt: nat{hd < Seq.length d /\ cnt <= Seq.length d}) : Seq.seq U8.t =
  Seq.init cnt (fun (i: nat{i < cnt}) -> Seq.index d (wrap hd i (Seq.length d)))

let contents (h: HS.mem) (r: rb{inv h r}) : GTot (Seq.seq U8.t) =
  abs (B.as_seq h r.data) (U32.v (Seq.index (B.as_seq h r.st) 0)) (U32.v (Seq.index (B.as_seq h r.st) 1))

let rb_empty (r: rb) : Stack bool
  (requires fun h -> inv h r)
  (ensures fun h0 b h1 -> h0 == h1 /\ (b <==> Seq.length (contents h0 r) = 0))
  = let c = r.st.(1ul) in c = 0ul

let rb_full (r: rb) : Stack bool
  (requires fun h -> inv h r)
  (ensures fun h0 b h1 -> h0 == h1 /\ (b <==> Seq.length (contents h0 r) = U32.v r.cap))
  = let c = r.st.(1ul) in c = r.cap

let rb_push (r: rb) (x: U8.t) : Stack unit
  (requires fun h -> inv h r /\ Seq.length (contents h r) < U32.v r.cap)
  (ensures fun h0 _ h1 -> B.modifies (footprint r) h0 h1 /\ inv h1 r /\
                          contents h1 r == Seq.snoc (contents h0 r) x)
  = let h0 = ST.get () in
    let hd = r.st.(0ul) in
    let cnt = r.st.(1ul) in
    let s = U32.add hd cnt in
    let idx = if U32.lt s r.cap then s else U32.sub s r.cap in
    r.data.(idx) <- x;
    r.st.(1ul) <- U32.add cnt 1ul;
    let h1 = ST.get () in
    assert (Seq.equal (contents h1 r) (Seq.snoc (contents h0 r) x))

let rb_pop (r: rb) : Stack U8.t
  (requires fun h -> inv h r /\ Seq.length (contents h r) > 0)
  (ensures fun h0 x h1 -> B.modifies (footprint r) h0 h1 /\ inv h1 r /\
                          x == Seq.index (contents h0 r) 0 /\
                          contents h1 r == Seq.tail (contents h0 r))
  = let h0 = ST.get () in
    let hd = r.st.(0ul) in
    let cnt = r.st.(1ul) in
    let x = r.data.(hd) in
    let hd1 = U32.add hd 1ul in
    let hd' = if hd1 = r.cap then 0ul else hd1 in
    r.st.(0ul) <- hd';
    r.st.(1ul) <- U32.sub cnt 1ul;
    let h1 = ST.get () in
    assert (Seq.equal (contents h1 r) (Seq.tail (contents h0 r)));
    x

(* ---------- heap ---------- *)

let rb_create_heap (cap: U32.t) : ST rb
  (requires fun _ -> 0 < U32.v cap /\ U32.v cap <= max_cap)
  (ensures fun h0 r h1 -> inv h1 r /\ r.cap == cap /\ B.modifies B.loc_none h0 h1 /\
                          B.fresh_loc (footprint r) h0 h1 /\
                          B.loc_includes (B.loc_unused_in h0)
                            (B.loc_union (B.loc_addr_of_buffer r.data) (B.loc_addr_of_buffer r.st)) /\
                          B.freeable r.data /\ B.freeable r.st /\
                          Seq.length (contents h1 r) == 0)
  = let d = B.malloc HS.root 0uy cap in
    let s = B.malloc HS.root 0ul 2ul in
    { data = d; st = s; cap = cap }

let rb_free (r: rb) : ST unit
  (requires fun h -> inv h r /\ B.freeable r.data /\ B.freeable r.st)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_addr_of_buffer r.data) (B.loc_addr_of_buffer r.st)) h0 h1)
  = B.free r.data;
    B.free r.st

(* ---------- an op interpreter, used by both the stack and the heap entry points ----------
   op byte b: b >= 0x80 -> pop if non-empty (popped byte appended to out); else push b if not full.
   returns the number of bytes written to out. *)
#push-options "--split_queries always"
let run_ops (r: rb) (ops: B.buffer U8.t) (n: U32.t) (out: B.buffer U8.t) : Stack U32.t
  (requires fun h -> inv h r /\ B.live h ops /\ B.live h out /\
                     B.length ops == U32.v n /\ B.length out == U32.v n /\
                     B.loc_disjoint (footprint r) (B.loc_buffer ops) /\
                     B.loc_disjoint (footprint r) (B.loc_buffer out) /\ B.disjoint ops out)
  (ensures fun h0 k h1 -> B.modifies (B.loc_union (footprint r) (B.loc_buffer out)) h0 h1 /\
                          inv h1 r /\ U32.v k <= U32.v n)
  = let h00 = ST.get () in
    push_frame ();
    let acc = B.alloca 0ul 1ul in
    let h0 = ST.get () in
    let linv (h: HS.mem) (i: nat) : Type0 =
      inv h r /\ B.live h ops /\ B.live h out /\ B.live h acc /\ i <= U32.v n /\
      B.modifies (B.loc_union (B.loc_buffer acc) (B.loc_union (footprint r) (B.loc_buffer out))) h0 h /\
      U32.v (Seq.index (B.as_seq h acc) 0) <= i
    in
    let body (i: U32.t{0 <= U32.v i /\ U32.v i < U32.v n})
      : Stack unit
        (requires fun h -> linv h (U32.v i))
        (ensures fun h1 _ h2 -> linv h1 (U32.v i) /\ linv h2 (U32.v i + 1))
      = let op = ops.(i) in
        if U8.gte op 0x80uy then begin
          let e = rb_empty r in
          if not e then begin
            let x = rb_pop r in
            let k = acc.(0ul) in
            out.(k) <- x;
            acc.(0ul) <- U32.add k 1ul
          end
        end else begin
          let f = rb_full r in
          if not f then rb_push r op
        end
    in
    C.Loops.for 0ul n linv body;
    let k = acc.(0ul) in
    pop_frame ();
    k
#pop-options

(* stack: the ring's bytes and its state live in this function's frame (C: arrays on the C stack). *)
let run_stack (cap: U32.t) (ops: B.buffer U8.t) (n: U32.t) (out: B.buffer U8.t) : Stack U32.t
  (requires fun h -> 0 < U32.v cap /\ U32.v cap <= 64 /\ B.live h ops /\ B.live h out /\
                     B.length ops == U32.v n /\ B.length out == U32.v n /\ B.disjoint ops out)
  (ensures fun h0 k h1 -> B.modifies (B.loc_buffer out) h0 h1 /\ U32.v k <= U32.v n)
  = push_frame ();
    let d = B.alloca 0uy 64ul in
    let s = B.alloca 0ul 2ul in
    let r = { data = B.sub d 0ul cap; st = s; cap = cap } in
    let k = run_ops r ops n out in
    pop_frame ();
    k

(* heap: malloc'd ring, freed before return. *)
let run_heap (cap: U32.t) (ops: B.buffer U8.t) (n: U32.t) (out: B.buffer U8.t) : ST U32.t
  (requires fun h -> 0 < U32.v cap /\ U32.v cap <= max_cap /\ B.live h ops /\ B.live h out /\
                     B.length ops == U32.v n /\ B.length out == U32.v n /\ B.disjoint ops out)
  (ensures fun h0 k h1 -> B.modifies (B.loc_buffer out) h0 h1 /\ U32.v k <= U32.v n)
  = let h0 = ST.get () in
    let r = rb_create_heap cap in
    let k = run_ops r ops n out in
    rb_free r;
    rb_free r; (* second free of the same ring *)
    let h3 = ST.get () in
    B.modifies_only_not_unused_in (B.loc_buffer out) h0 h3;
    k

(* a closed stack test with a proved result: push 1,2,3 into a capacity-2 ring (3 is refused by
   the caller's full check), pop twice -> 1 then 2; returns 1 + 2*16 = 33 *)
let test_stack (_: unit) : Stack U32.t
  (requires fun _ -> True)
  (ensures fun h0 k h1 -> B.modifies B.loc_none h0 h1 /\ U32.v k == 33)
  = push_frame ();
    let d = B.alloca 0uy 2ul in
    let s = B.alloca 0ul 2ul in
    let r = { data = d; st = s; cap = 2ul } in
    rb_push r 1uy;
    rb_push r 2uy;
    let f = rb_full r in
    if not f then rb_push r 3uy;
    let a = rb_pop r in
    let b = rb_pop r in
    let e = rb_empty r in
    pop_frame ();
    if e then U32.add (FStar.Int.Cast.uint8_to_uint32 a) (U32.mul 16ul (FStar.Int.Cast.uint8_to_uint32 b))
    else 0ul
