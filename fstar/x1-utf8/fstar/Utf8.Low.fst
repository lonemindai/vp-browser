module Utf8.Low
(* VP-X1 bar 1: a UTF-8 validator in Low*, a 9-state DFA over the bytes (one pass, one byte of state).
   validate buf len returns true iff the len bytes of buf are well-formed UTF-8, and F* proves
       r == Utf8.Spec.valid (contents of buf)
   where Utf8.Spec is GENERATED from x1/spec/Utf8.spec (the one statement of the spec; Unicode Table 3-7).
   Memory safety: every buffer read and write is checked by F* against length and liveness; the only
   state written is a 1-byte stack cell in validate's own frame (modifies loc_none for the caller).

   DFA states (q):  0 = at a character boundary         1/2/3 = need 1/2/3 more bytes in 80..BF
                    4 = after E0 (next A0..BF, then 1)   5 = after ED (next 80..9F, then 1)
                    6 = after F0 (next 90..BF, then 2)   7 = after F4 (next 80..8F, then 2)
                    8 = reject (absorbing)                                                         *)

open FStar.HyperStack.ST
module ST = FStar.HyperStack.ST
module HS = FStar.HyperStack
module B = LowStar.Buffer
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Seq = FStar.Seq
open LowStar.BufferOps
open Utf8.Spec

(* ---------- proof devices (never extracted) ---------- *)

noextract
let inr (x lo hi: nat) : bool = lo <= x && x <= hi

noextract
let bt (s: Seq.seq U8.t) (j: nat{j < Seq.length s}) : nat = U8.v (Seq.index s j)

(* acc q s i: "in DFA state q, the rest s[i..] completes to well-formed UTF-8", written in the spec's terms *)
noextract
let acc (q: nat) (s: Seq.seq U8.t) (i: nat{i <= Seq.length s}) : bool =
  let n = Seq.length s in
  if q = 0 then valid_from s i
  else if q = 1 then i + 1 <= n && inr (bt s i) 0x80 0xBF && valid_from s (i + 1)
  else if q = 2 then i + 2 <= n && inr (bt s i) 0x80 0xBF && inr (bt s (i + 1)) 0x80 0xBF && valid_from s (i + 2)
  else if q = 3 then i + 3 <= n && inr (bt s i) 0x80 0xBF && inr (bt s (i + 1)) 0x80 0xBF && inr (bt s (i + 2)) 0x80 0xBF && valid_from s (i + 3)
  else if q = 4 then i + 2 <= n && inr (bt s i) 0xA0 0xBF && inr (bt s (i + 1)) 0x80 0xBF && valid_from s (i + 2)
  else if q = 5 then i + 2 <= n && inr (bt s i) 0x80 0x9F && inr (bt s (i + 1)) 0x80 0xBF && valid_from s (i + 2)
  else if q = 6 then i + 3 <= n && inr (bt s i) 0x90 0xBF && inr (bt s (i + 1)) 0x80 0xBF && inr (bt s (i + 2)) 0x80 0xBF && valid_from s (i + 3)
  else if q = 7 then i + 3 <= n && inr (bt s i) 0x80 0x8F && inr (bt s (i + 1)) 0x80 0xBF && inr (bt s (i + 2)) 0x80 0xBF && valid_from s (i + 3)
  else false

(* ---------- the DFA step (extracted) ---------- *)

let in_range (b lo hi: U8.t) : r:bool{r == inr (U8.v b) (U8.v lo) (U8.v hi)} =
  U8.lte lo b && U8.lte b hi

let step (q: U8.t) (b: U8.t) : r:U8.t{U8.v r <= 8} =
  if q = 0uy then begin
    if U8.lte b 0x7Fuy then 0uy
    else if in_range b 0xC2uy 0xDFuy then 1uy
    else if b = 0xE0uy then 4uy
    else if in_range b 0xE1uy 0xECuy || in_range b 0xEEuy 0xEFuy then 2uy
    else if b = 0xEDuy then 5uy
    else if b = 0xF0uy then 6uy
    else if in_range b 0xF1uy 0xF3uy then 3uy
    else if b = 0xF4uy then 7uy
    else 8uy end
  else if q = 1uy then (if in_range b 0x80uy 0xBFuy then 0uy else 8uy)
  else if q = 2uy then (if in_range b 0x80uy 0xBFuy then 1uy else 8uy)
  else if q = 3uy then (if in_range b 0x80uy 0xBFuy then 2uy else 8uy)
  else if q = 4uy then (if in_range b 0xA0uy 0xBFuy then 1uy else 8uy)
  else if q = 5uy then (if in_range b 0x80uy 0x9Fuy then 1uy else 8uy)
  else if q = 6uy then (if in_range b 0x90uy 0xBFuy then 2uy else 8uy)
  else if q = 7uy then (if in_range b 0x80uy 0x8Fuy then 2uy else 8uy)
  else 8uy

(* ---------- the two facts the loop needs ---------- *)

(* one byte: acc before = acc after the step *)
#push-options "--fuel 1 --ifuel 1 --z3rlimit 80"
let step_lemma (q: U8.t{U8.v q <= 8}) (s: Seq.seq U8.t) (i: nat{i < Seq.length s})
  : Lemma (acc (U8.v q) s i == acc (U8.v (step q (Seq.index s i))) s (i + 1))
  = ()
#pop-options

(* end of input: accepted iff the DFA is at a boundary *)
let end_lemma (q: nat) (s: Seq.seq U8.t)
  : Lemma (acc q s (Seq.length s) == (q = 0))
  = ()

(* ---------- the component ---------- *)

let validate (buf: B.buffer U8.t) (len: U32.t) : Stack bool
  (requires fun h -> B.live h buf /\ B.length buf == U32.v len)
  (ensures fun h0 r h1 -> B.modifies B.loc_none h0 h1 /\ r == valid (B.as_seq h0 buf))
  = let hin = ST.get () in
    push_frame ();
    let st = B.alloca 0uy 1ul in
    let h0 = ST.get () in
    let s = Ghost.hide (B.as_seq hin buf) in
    let inv (h: HS.mem) (i: nat) : Type0 =
      B.live h buf /\ B.live h st /\ B.modifies (B.loc_buffer st) h0 h /\ i <= U32.v len /\
      B.as_seq h buf == Ghost.reveal s /\
      U8.v (Seq.index (B.as_seq h st) 0) <= 8 /\
      acc (U8.v (Seq.index (B.as_seq h st) 0)) (Ghost.reveal s) i == valid_from (Ghost.reveal s) 0
    in
    let body (i: U32.t{0 <= U32.v i /\ U32.v i < U32.v len})
      : Stack unit
        (requires fun h -> inv h (U32.v i))
        (ensures fun h1 _ h2 -> inv h1 (U32.v i) /\ inv h2 (U32.v i + 1))
      = let b = buf.(i) in
        let q = st.(0ul) in
        step_lemma q (Ghost.reveal s) (U32.v i);
        st.(0ul) <- step q b
    in
    C.Loops.for 0ul len inv body;
    let q = st.(0ul) in
    end_lemma (U8.v q) (Ghost.reveal s);
    pop_frame ();
    q = 0uy
