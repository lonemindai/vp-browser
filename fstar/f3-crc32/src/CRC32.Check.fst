module CRC32.Check
(* VP-F3: the spec's byte step `upd` (8 bit steps of the reflected register), computed by F*'s
   normalizer with no SMT, gives the standard check value: feeding "123456789" into 0xFFFFFFFF and
   XORing 0xFFFFFFFF at the end is 0xCBF43926. (FStar.Seq is abstract to the normalizer, so the nine
   `upd` calls are written out here in the order `fold` applies them, left to right.) *)
open CRC32.Spec

let check_value ()
  : Lemma (FStar.UInt32.logxor
            (upd (upd (upd (upd (upd (upd (upd (upd (upd 0xFFFFFFFFul 0x31uy) 0x32uy) 0x33uy) 0x34uy)
                 0x35uy) 0x36uy) 0x37uy) 0x38uy) 0x39uy) 0xFFFFFFFFul == 0xCBF43926ul)
  = assert_norm (FStar.UInt32.logxor
            (upd (upd (upd (upd (upd (upd (upd (upd (upd 0xFFFFFFFFul 0x31uy) 0x32uy) 0x33uy) 0x34uy)
                 0x35uy) 0x36uy) 0x37uy) 0x38uy) 0x39uy) 0xFFFFFFFFul == 0xCBF43926ul)

(* the empty input: fold returns its start value, so CRC-32("") = 0 *)
let empty_value () : Lemma (crc32 (FStar.Seq.empty #FStar.UInt8.t) == 0ul) =
  assert (FStar.Seq.length (FStar.Seq.empty #FStar.UInt8.t) == 0);
  assert (fold 0xFFFFFFFFul (FStar.Seq.empty #FStar.UInt8.t) == 0xFFFFFFFFul);
  assert_norm (FStar.UInt32.logxor 0xFFFFFFFFul 0xFFFFFFFFul == 0ul);
  assert_norm (FStar.UInt32.logxor 0ul 0xFFFFFFFFul == 0xFFFFFFFFul)

(* fold peels off the LAST byte, so appending one byte is one more upd *)
let fold_snoc (c: FStar.UInt32.t) (s: FStar.Seq.seq FStar.UInt8.t) (b: FStar.UInt8.t)
  : Lemma (fold c (FStar.Seq.snoc s b) == upd (fold c s) b)
  = let s' = FStar.Seq.snoc s b in
    let n = FStar.Seq.length s in
    assert (FStar.Seq.equal (FStar.Seq.slice s' 0 n) s);
    assert (FStar.Seq.index s' n == b)

(* the check string "123456789" as the 9-byte sequence the spec takes *)
let check_string : FStar.Seq.seq FStar.UInt8.t =
  FStar.Seq.seq_of_list [0x31uy; 0x32uy; 0x33uy; 0x34uy; 0x35uy; 0x36uy; 0x37uy; 0x38uy; 0x39uy]

(* the spec's CRC-32 of that sequence is 0xCBF43926: the 9-byte sequence is the empty sequence
   with the bytes appended in order, fold_snoc turns each append into one upd, and check_value
   evaluates the resulting chain *)
let check_value_seq () : Lemma (crc32 check_string == 0xCBF43926ul) =
  let open FStar.Seq in
  let s0 : seq FStar.UInt8.t = empty in
  let s1 = snoc s0 0x31uy in let s2 = snoc s1 0x32uy in let s3 = snoc s2 0x33uy in
  let s4 = snoc s3 0x34uy in let s5 = snoc s4 0x35uy in let s6 = snoc s5 0x36uy in
  let s7 = snoc s6 0x37uy in let s8 = snoc s7 0x38uy in let s9 = snoc s8 0x39uy in
  assert_norm (List.Tot.length [0x31uy; 0x32uy; 0x33uy; 0x34uy; 0x35uy; 0x36uy; 0x37uy; 0x38uy; 0x39uy] == 9);
  assert_norm (List.Tot.index [0x31uy; 0x32uy; 0x33uy; 0x34uy; 0x35uy; 0x36uy; 0x37uy; 0x38uy; 0x39uy] 0 == 0x31uy);
  assert (equal s9 check_string);
  let c = 0xFFFFFFFFul in
  assert (length s0 == 0);
  assert (fold c s0 == c);
  fold_snoc c s0 0x31uy; fold_snoc c s1 0x32uy; fold_snoc c s2 0x33uy; fold_snoc c s3 0x34uy;
  fold_snoc c s4 0x35uy; fold_snoc c s5 0x36uy; fold_snoc c s6 0x37uy; fold_snoc c s7 0x38uy;
  fold_snoc c s8 0x39uy;
  assert_norm (FStar.UInt32.logxor 0ul 0xFFFFFFFFul == 0xFFFFFFFFul);
  check_value ()
