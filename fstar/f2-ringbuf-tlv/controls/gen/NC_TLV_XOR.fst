module NC_TLV_XOR
(* VP-F2 bar 2: a Low* parser for a byte buffer of TLV records:
     record = tag (1 byte) | length L (2 bytes, big-endian) | value (L bytes)
   The input is well formed iff the records tile it exactly. `parse` returns the number of records and
   writes the XOR of all value bytes to *out_xor; on malformed input it returns 0xFFFFFFFF and leaves
   *out_xor alone. Proved: every read is in bounds for ANY input length (the only precondition on the
   input is that len is its true length), and the result equals the pure spec `spec`. *)

open FStar.Mul
open FStar.HyperStack.ST
module ST = FStar.HyperStack.ST
module HS = FStar.HyperStack
module B = LowStar.Buffer
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Seq = FStar.Seq
module Cast = FStar.Int.Cast
open LowStar.BufferOps

inline_for_extraction noextract
let err : U32.t = 0xFFFFFFFFul

(* XOR of s[i..j) *)
noextract
let rec xor_range (s: Seq.seq U8.t) (i: nat) (j: nat{i <= j /\ j <= Seq.length s})
  : Tot U8.t (decreases (j - i))
  = if i = j then 0uy else U8.logxor (xor_range s i (j - 1)) (Seq.index s (j - 1))

(* the spec, accumulator style: from position pos with c records and xor x so far *)
noextract
let rec spec_acc (s: Seq.seq U8.t) (pos: nat{pos <= Seq.length s}) (c: nat) (x: U8.t)
  : Tot (option (nat & U8.t)) (decreases (Seq.length s - pos))
  = let n = Seq.length s in
    if pos = n then Some (c, x)
    else if n - pos < 3 then None
    else
      let l = 256 * U8.v (Seq.index s (pos + 1)) + U8.v (Seq.index s (pos + 2)) in
      if n - pos - 3 < l then None
      else spec_acc s (pos + 3 + l) (c + 1) (U8.logxor x (xor_range s (pos + 3) (pos + 3 + l)))

(* one unfolding of spec_acc, stated as a lemma so the loop body can cite it *)
let spec_step (s: Seq.seq U8.t) (pos: nat{pos <= Seq.length s}) (c: nat) (x: U8.t)
  : Lemma (spec_acc s pos c x ==
           (let n = Seq.length s in
            if pos = n then Some (c, x)
            else if n - pos < 3 then None
            else
              let l = 256 * U8.v (Seq.index s (pos + 1)) + U8.v (Seq.index s (pos + 2)) in
              if n - pos - 3 < l then None
              else spec_acc s (pos + 3 + l) (c + 1) (U8.logxor x (xor_range s (pos + 3) (pos + 3 + l)))))
  = ()

noextract
let spec (s: Seq.seq U8.t) : option (nat & U8.t) = spec_acc s 0 0 0uy

(* XOR of b[start .. start+len) *)
let xor_buf (b: B.buffer U8.t) (start: U32.t) (len: U32.t) : Stack U8.t
  (requires fun h -> B.live h b /\ U32.v start + U32.v len <= B.length b)
  (ensures fun h0 r h1 -> B.modifies B.loc_none h0 h1 /\
                          r == xor_range (B.as_seq h0 b) (U32.v start) (U32.v start + U32.v len))
  = let hin = ST.get () in
    push_frame ();
    let acc = B.alloca 0uy 1ul in
    let h0 = ST.get () in
    let inv (h: HS.mem) (i: nat) : Type0 =
      B.live h b /\ B.live h acc /\ B.modifies (B.loc_buffer acc) h0 h /\ i <= U32.v len /\
      B.as_seq h b == B.as_seq hin b /\
      Seq.index (B.as_seq h acc) 0 == xor_range (B.as_seq hin b) (U32.v start) (U32.v start + i)
    in
    let body (i: U32.t{0 <= U32.v i /\ U32.v i < U32.v len})
      : Stack unit
        (requires fun h -> inv h (U32.v i))
        (ensures fun h1 _ h2 -> inv h1 (U32.v i) /\ inv h2 (U32.v i + 1))
      = let y = b.(U32.add (U32.add start i) 1ul) in
        let a = acc.(0ul) in
        acc.(0ul) <- U8.logxor a y
    in
    C.Loops.for 0ul len inv body;
    let r = acc.(0ul) in
    pop_frame ();
    r

#push-options "--z3rlimit 100 --fuel 0 --ifuel 1 --split_queries always"
(* loop state, in one stack buffer: st.(0) = pos, st.(1) = records so far, st.(2) = 0 running / 1 ok / 2 malformed *)
let parse (b: B.buffer U8.t) (len: U32.t) (out_xor: B.buffer U8.t) : Stack U32.t
  (requires fun h -> B.live h b /\ B.live h out_xor /\ B.length out_xor == 1 /\
                     B.disjoint b out_xor /\ B.length b == U32.v len)
  (ensures fun h0 r h1 -> B.modifies (B.loc_buffer out_xor) h0 h1 /\
     (match spec (B.as_seq h0 b) with
      | None -> r == err
      | Some (c, x) -> U32.v r == c /\ r <> err /\ Seq.index (B.as_seq h1 out_xor) 0 == x))
  = let hin = ST.get () in
    push_frame ();
    let st = B.alloca 0ul 3ul in
    let xs = B.alloca 0uy 1ul in
    let h0 = ST.get () in
    let pinv (h: HS.mem) : GTot Type0 =
      B.live h b /\ B.live h st /\ B.live h xs /\ B.live h out_xor /\
      B.modifies (B.loc_union (B.loc_buffer st) (B.loc_buffer xs)) h0 h /\
      B.as_seq h b == B.as_seq hin b /\
      (let pos = U32.v (Seq.index (B.as_seq h st) 0) in
       let c = U32.v (Seq.index (B.as_seq h st) 1) in
       let status = U32.v (Seq.index (B.as_seq h st) 2) in
       let x = Seq.index (B.as_seq h xs) 0 in
       pos <= U32.v len /\ 3 * c <= pos /\ status <= 2 /\
       (status = 0 ==> spec_acc (B.as_seq hin b) pos c x == spec (B.as_seq hin b)) /\
       (status = 1 ==> spec (B.as_seq hin b) == Some (c, x)) /\
       (status = 2 ==> spec (B.as_seq hin b) == None))
    in
    let tpost (t: bool) (h: HS.mem) : GTot Type0 = pinv h /\ (t <==> U32.v (Seq.index (B.as_seq h st) 2) = 0) in
    let test () : Stack bool
      (requires fun h -> pinv h)
      (ensures fun _ t h1 -> tpost t h1)
      = let status = st.(2ul) in status = 0ul
    in
    let body () : Stack unit
      (requires fun h -> tpost true h)
      (ensures fun _ _ h1 -> pinv h1)
      = let pos = st.(0ul) in
        let c = st.(1ul) in
        let x = xs.(0ul) in
        spec_step (B.as_seq hin b) (U32.v pos) (U32.v c) x;
        if pos = len then st.(2ul) <- 1ul
        else if U32.lt (U32.sub len pos) 3ul then st.(2ul) <- 2ul
        else begin
          let hb = b.(U32.add pos 1ul) in
          let lb = b.(U32.add pos 2ul) in
          let hi = Cast.uint8_to_uint32 hb in
          let lo = Cast.uint8_to_uint32 lb in
          let l = U32.add (U32.mul hi 256ul) lo in
          if U32.lt (U32.sub (U32.sub len pos) 3ul) l then st.(2ul) <- 2ul
          else begin
            assert (U32.v l == 256 * U8.v hb + U8.v lb);
            assert (U32.v c + 1 < 0xFFFFFFFF);
            let start = U32.add pos 3ul in
            let ha = ST.get () in
            let v = xor_buf b start l in
            let hb' = ST.get () in
            B.modifies_trans (B.loc_union (B.loc_buffer st) (B.loc_buffer xs)) h0 ha B.loc_none hb';
            xs.(0ul) <- U8.logxor x v;
            st.(0ul) <- U32.add start l;
            st.(1ul) <- U32.add c 1ul;
            let h3 = ST.get () in
            assert (B.modifies (B.loc_union (B.loc_buffer st) (B.loc_buffer xs)) h0 h3);
            assert (B.as_seq h3 b == B.as_seq hin b);
            assert (U32.v (Seq.index (B.as_seq h3 st) 0) == U32.v pos + 3 + U32.v l);
            assert (U32.v (Seq.index (B.as_seq h3 st) 1) == U32.v c + 1);
            assert (U32.v (Seq.index (B.as_seq h3 st) 2) == 0);
            assert (Seq.index (B.as_seq h3 xs) 0 == U8.logxor x v);
            assert (spec_acc (B.as_seq hin b) (U32.v pos) (U32.v c) x ==
                    spec_acc (B.as_seq hin b) (U32.v pos + 3 + U32.v l) (U32.v c + 1) (U8.logxor x v))
          end
        end
    in
    assert (pinv h0);
    C.Loops.while #pinv #tpost test body;
    let status = st.(2ul) in
    let c = st.(1ul) in
    let x = xs.(0ul) in
    let r = if status = 1ul then (out_xor.(0ul) <- x; c) else err in
    let h2 = ST.get () in
    assert (status = 1ul ==> (spec (B.as_seq hin b) == Some (U32.v c, x) /\ r == c /\ r <> err /\
                             Seq.index (B.as_seq h2 out_xor) 0 == x));
    assert (status <> 1ul ==> (spec (B.as_seq hin b) == None /\ r == err));
    pop_frame ();
    let hf = ST.get () in
    assert (B.modifies (B.loc_buffer out_xor) hin hf);
    assert (B.as_seq hf out_xor == B.as_seq h2 out_xor);
    assert (match spec (B.as_seq hin b) with
            | None -> r == err
            | Some (c', x') -> U32.v r == c' /\ r <> err /\ Seq.index (B.as_seq hf out_xor) 0 == x');
    r
#pop-options
