module CRC32.Spec
(* VP-F3: the pure F* specification of CRC-32 (ISO-HDLC / IEEE 802.3, as zlib, PNG and gzip use it):
   reflected polynomial 0xEDB88320, register initialised to 0xFFFFFFFF, one bit shifted out per step,
   final XOR with 0xFFFFFFFF. This is the bit-at-a-time definition (RFC 1952 section 8 / zlib's
   "crc32_little" reference without tables): 8 shift steps per input byte, no table.
   zlib's API is crc32(crc, buf, len) = ~fold(~crc, buf); `crc32_z` below states exactly that,
   so crc32_z 0 s is the standard CRC-32 of s and chained calls compose as in zlib. *)

module U32 = FStar.UInt32
module U8 = FStar.UInt8
module Seq = FStar.Seq
module Cast = FStar.Int.Cast

noextract
let poly : U32.t = 0xEDB88320ul

(* one bit step of the reflected shift register *)
noextract
let step (c: U32.t) : U32.t =
  if U32.logand c 1ul = 1ul then U32.logxor (U32.shift_right c 1ul) poly
  else U32.shift_right c 1ul

noextract
let rec steps (k: nat) (c: U32.t) : Tot U32.t (decreases k) =
  if k = 0 then c else steps (k - 1) (step c)

(* feed one byte: XOR it into the low 8 bits, then 8 bit steps *)
noextract
let upd (c: U32.t) (b: U8.t) : U32.t = steps 8 (U32.logxor c (Cast.uint8_to_uint32 b))

(* the register after feeding all of s, left to right, from register value c *)
noextract
let rec fold (c: U32.t) (s: Seq.seq U8.t) : Tot U32.t (decreases (Seq.length s)) =
  let n = Seq.length s in
  if n = 0 then c else upd (fold c (Seq.slice s 0 (n - 1))) (Seq.index s (n - 1))

(* zlib semantics: crc32(crc, s) = ~fold(~crc, s); the CRC-32 of s is crc32_z 0ul s *)
noextract
let crc32_z (crc: U32.t) (s: Seq.seq U8.t) : U32.t =
  U32.logxor (fold (U32.logxor crc 0xFFFFFFFFul) s) 0xFFFFFFFFul

noextract
let crc32 (s: Seq.seq U8.t) : U32.t = crc32_z 0ul s
