/-! VP-B9: form submission URLs (the `application/x-www-form-urlencoded` serializer and parser).

`encode` is the WHATWG URL Standard's urlencoded byte serializer (§5.2, "urlencoded serializing"),
applied to the UTF-8 bytes of a string:

* the bytes of ASCII letters and digits and of `*`, `-`, `.`, `_` are kept as their character;
* the space byte 0x20 becomes `+`;
* every other byte becomes `%XX`, two uppercase hexadecimal digits.

`decode` is the matching parser step (§5.1, "urlencoded parsing", for one name or value):
`+` becomes the byte 0x20, `%XX` with two hex digits (either case) becomes the byte, any other
`%` stays the byte 0x25, any other character contributes its own UTF-8 bytes; the bytes are then
read as UTF-8 with invalid sequences replaced by U+FFFD (core's `String.fromUTF8Lossy`).

Theorems:
* `decode_encode` (**the URL theorem**): `decode (encode s) = s` for every string `s`.
* `unpct_encL`: at the byte level, the parser returns exactly the bytes the serializer was given.
* `encode_safe`: the serializer never outputs `&`, `=`, `#` or a space (so a query built from
  encoded names and values splits back into the same pairs; `decQuery_encQuery`).
* `decQuery_encQuery`: a whole query `n1=v1&n2=v2&…` built by `encQuery` parses back to the
  same list of (name, value) pairs.
* `byte_table`: the per-byte facts (256 cases) behind both, checked by the kernel with `decide`.
* Negative control `unpctNoPlus_breaks`: a parser that leaves `+` alone does not invert the
  serializer (the bytes of `a b` come back as those of `a+b`). -/
namespace Nav.Url

/-- The bytes the serializer keeps as themselves: ASCII digits, letters, `*`, `-`, `.`, `_`. -/
def keepB (n : Nat) : Bool :=
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
  n == 42 || n == 45 || n == 46 || n == 95

/-- Uppercase hexadecimal digit of `n < 16`. -/
def hexd (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

def isHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

/-- Value of a hexadecimal digit (either case). -/
def hv (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - 48
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
  else c.toNat - 87

/-- One byte, serialized. -/
def encByte (b : UInt8) : List Char :=
  if keepB b.toNat then [Char.ofNat b.toNat]
  else if b.toNat = 32 then ['+']
  else ['%', hexd (b.toNat / 16), hexd (b.toNat % 16)]

/-- The serializer on a list of bytes. -/
def encBytes (l : List UInt8) : List Char := l.flatMap encByte

/-- The serializer's characters for a string: its UTF-8 bytes, serialized. -/
def encL (s : String) : List Char := encBytes s.toByteArray.data.toList

def encode (s : String) : String := String.ofList (encL s)

/-- The parser, characters to bytes. -/
def unpct : List Char → List UInt8
  | [] => []
  | c :: r =>
    if c = '+' then 32 :: unpct r
    else if c = '%' then
      match r with
      | h1 :: h2 :: r' =>
        if isHex h1 && isHex h2 then UInt8.ofNat (hv h1 * 16 + hv h2) :: unpct r'
        else 37 :: unpct (h1 :: h2 :: r')
      | r => 37 :: unpct r
    else String.utf8EncodeChar c ++ unpct r

def decodeL (l : List Char) : String := String.fromUTF8Lossy ⟨(unpct l).toArray⟩

def decode (s : String) : String := decodeL s.toList

/-! ### The per-byte table -/

/-- What must hold of the serialization of byte `n`: the parser reads it back as `n` (whatever
follows), and it contains none of `&`, `=`, `#`, space. -/
def goodB (n : Nat) : Bool :=
  let b := UInt8.ofNat n
  let l := encByte b
  l.all (fun c => c != '&' && c != '=' && c != '#' && c != ' ') &&
  match l with
  | [c] => (c != '+' && c != '%' && String.utf8EncodeChar c == [b]) || (c == '+' && b == 32)
  | [p, h1, h2] => p == '%' && isHex h1 && isHex h2 && UInt8.ofNat (hv h1 * 16 + hv h2) == b
  | _ => false

/-- All 256 bytes satisfy the table (kernel evaluation, `decide +kernel`: the kernel reduces
the Boolean check; no extra axiom). -/
theorem byte_table_all : (List.range 256).all goodB = true := by decide +kernel

theorem byte_table : ∀ n, n < 256 → goodB n = true := by
  intro n hn
  have := byte_table_all
  rw [List.all_eq_true] at this
  exact this n (List.mem_range.mpr hn)

/-! The parser's three kinds of step. -/

theorem unpct_plus (r : List Char) : unpct ('+' :: r) = 32 :: unpct r := by
  conv => lhs; rw [unpct.eq_def]
  simp

theorem unpct_pct (h1 h2 : Char) (r : List Char) (ha : isHex h1 = true) (hb : isHex h2 = true) :
    unpct ('%' :: h1 :: h2 :: r) = UInt8.ofNat (hv h1 * 16 + hv h2) :: unpct r := by
  conv => lhs; rw [unpct.eq_def]
  simp [ha, hb]

theorem unpct_other (c : Char) (r : List Char) (h1 : c ≠ '+') (h2 : c ≠ '%') :
    unpct (c :: r) = String.utf8EncodeChar c ++ unpct r := by
  conv => lhs; rw [unpct.eq_def]
  simp [h1, h2]

theorem goodB_byte (b : UInt8) : goodB b.toNat = true := byte_table _ b.toNat_lt

/-- The parser reads one serialized byte back, whatever follows it. -/
theorem unpct_encByte (b : UInt8) (rest : List Char) :
    unpct (encByte b ++ rest) = b :: unpct rest := by
  have h := goodB_byte b
  simp only [goodB, UInt8.ofNat_toNat, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  generalize encByte b = l at h ⊢
  match l, h with
  | [], h => simp at h
  | [_, _], h => simp at h
  | _ :: _ :: _ :: _ :: _, h => simp at h
  | [c], h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
    · rw [List.singleton_append, unpct_other c rest h1 h2, h3, List.singleton_append]
    · subst h1; subst h2; rw [List.singleton_append, unpct_plus]
  | [p, h1, h2], h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hp, ha⟩, hb⟩, hc⟩ := h
    subst hp
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      unpct_pct h1 h2 rest ha hb, hc]

theorem unpct_encBytes : ∀ (l : List UInt8), unpct (encBytes l) = l
  | [] => by simp [encBytes, unpct]
  | b :: l => by
    have ih := unpct_encBytes l
    simp only [encBytes, List.flatMap_cons] at ih ⊢
    rw [unpct_encByte, ih]

/-- At the byte level the parser inverts the serializer. -/
theorem unpct_encL (s : String) : unpct (encL s) = s.toByteArray.data.toList :=
  unpct_encBytes _

/-- **The URL theorem.** Decoding the encoding of any string gives the string back. -/
theorem decode_encode (s : String) : decode (encode s) = s := by
  simp only [decode, encode, decodeL, String.toList_ofList, unpct_encL, Array.toArray_toList]
  exact String.fromUTF8Lossy_toByteArray

/-! ### The serializer's alphabet -/

theorem encByte_safe (b : UInt8) : ∀ c ∈ encByte b, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '#' ∧ c ≠ ' ' := by
  have h := goodB_byte b
  simp only [goodB, UInt8.ofNat_toNat, Bool.and_eq_true, List.all_eq_true] at h
  intro c hc
  have := h.1 c hc
  simp only [bne_iff_ne, ne_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem encBytes_safe (l : List UInt8) : ∀ c ∈ encBytes l, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '#' ∧ c ≠ ' ' := by
  intro c hc
  simp only [encBytes, List.mem_flatMap] at hc
  obtain ⟨b, _, hb⟩ := hc
  exact encByte_safe b c hb

/-- The serializer never outputs `&`, `=`, `#` or a space. -/
theorem encode_safe (s : String) : ∀ c ∈ (encode s).toList, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '#' ∧ c ≠ ' ' := by
  simp only [encode, String.toList_ofList, encL]
  exact encBytes_safe _

/-! ### Whole queries -/

/-- Split at every `sep`. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    if c = sep then [] :: splitOn sep r
    else match splitOn sep r with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs

/-- Split at the first `sep` (no `sep`: everything is the first part, the second is empty). -/
def splitFirst (sep : Char) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r => if c = sep then ([], r) else let p := splitFirst sep r; (c :: p.1, p.2)

/-- `&`-join. -/
def joinAmp : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: r => x ++ '&' :: joinAmp (y :: r)

/-- One `name=value` piece of a query. -/
def segOf (p : String × String) : List Char := encL p.1 ++ '=' :: encL p.2

/-- The query a GET form submits: `name=value` pairs, serialized, joined by `&`. -/
def encQueryL (ps : List (String × String)) : List Char := joinAmp (ps.map segOf)

def encQuery (ps : List (String × String)) : String := String.ofList (encQueryL ps)

/-- One piece of a query, parsed: split at its first `=`, both halves decoded. -/
def pairOf (x : List Char) : String × String :=
  let p := splitFirst '=' x; (decodeL p.1, decodeL p.2)

/-- The parser for a whole query: split on `&`, skip empty pieces, parse each piece. -/
def decQueryL (q : List Char) : List (String × String) :=
  ((splitOn '&' q).filter (fun x => !x.isEmpty)).map pairOf

def decQuery (q : String) : List (String × String) := decQueryL q.toList

theorem splitOn_append (sep : Char) (a b : List Char) (ha : ∀ c ∈ a, c ≠ sep) :
    splitOn sep (a ++ sep :: b) = a :: splitOn sep b := by
  induction a with
  | nil => simp [splitOn]
  | cons c r ih =>
    have hc : c ≠ sep := ha c (by simp)
    have ih := ih (fun d hd => ha d (by simp [hd]))
    simp only [List.cons_append, splitOn, hc, ↓reduceIte, ih]

theorem splitOn_noSep (sep : Char) (a : List Char) (ha : ∀ c ∈ a, c ≠ sep) :
    splitOn sep a = [a] := by
  induction a with
  | nil => simp [splitOn]
  | cons c r ih =>
    have hc : c ≠ sep := ha c (by simp)
    have ih := ih (fun d hd => ha d (by simp [hd]))
    simp only [splitOn, hc, ↓reduceIte, ih]

theorem splitFirst_append (sep : Char) (a b : List Char) (ha : ∀ c ∈ a, c ≠ sep) :
    splitFirst sep (a ++ sep :: b) = (a, b) := by
  induction a with
  | nil => simp [splitFirst]
  | cons c r ih =>
    have hc : c ≠ sep := ha c (by simp)
    have ih := ih (fun d hd => ha d (by simp [hd]))
    simp only [List.cons_append, splitFirst, hc, ↓reduceIte, ih]

theorem splitOn_joinAmp : ∀ (xs : List (List Char)), xs ≠ [] → (∀ x ∈ xs, ∀ c ∈ x, c ≠ '&') →
    splitOn '&' (joinAmp xs) = xs
  | [], h, _ => absurd rfl h
  | [x], _, hx => by simp only [joinAmp]; exact splitOn_noSep '&' x (hx x (by simp))
  | x :: y :: r, _, hx => by
    simp only [joinAmp]
    rw [splitOn_append '&' x _ (hx x (by simp)),
      splitOn_joinAmp (y :: r) (by simp) (fun z hz => hx z (List.mem_cons_of_mem _ hz))]

theorem encL_safe (s : String) : ∀ c ∈ encL s, c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '#' ∧ c ≠ ' ' :=
  encBytes_safe _

theorem decodeL_encL (s : String) : decodeL (encL s) = s := by
  have := decode_encode s
  simpa only [decode, encode, String.toList_ofList] using this

theorem pairOf_segOf (p : String × String) : pairOf (segOf p) = p := by
  simp only [pairOf, segOf]
  rw [splitFirst_append '=' (encL p.1) (encL p.2) (fun c hc => (encL_safe _ c hc).2.1), decodeL_encL, decodeL_encL]

theorem segOf_noAmp (p : String × String) : ∀ c ∈ segOf p, c ≠ '&' := by
  intro c hc
  simp only [segOf, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | hc
  · exact (encL_safe _ c hc).1
  · subst hc; decide
  · exact (encL_safe _ c hc).1

theorem segOf_ne (p : String × String) : (segOf p).isEmpty = false := by
  simp [segOf]

theorem map_pairOf_segOf : ∀ (ps : List (String × String)), (ps.map segOf).map pairOf = ps
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, pairOf_segOf, map_pairOf_segOf ps]

theorem filter_segOf : ∀ (ps : List (String × String)),
    (ps.map segOf).filter (fun x => !x.isEmpty) = ps.map segOf
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, List.filter_cons, segOf_ne, Bool.not_false, ↓reduceIte, filter_segOf ps]

/-- **The query theorem.** A query built from encoded pairs parses back to the same pairs. -/
theorem decQuery_encQuery (ps : List (String × String)) : decQuery (encQuery ps) = ps := by
  simp only [decQuery, encQuery, String.toList_ofList, encQueryL, decQueryL]
  cases ps with
  | nil => rfl
  | cons p ps =>
    rw [splitOn_joinAmp _ (by simp) (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨q, _, rfl⟩ := hx
      exact segOf_noAmp q), filter_segOf, map_pairOf_segOf]

/-! ### Negative control -/

/-- A parser that does not turn `+` back into a space. -/
def unpctNoPlus : List Char → List UInt8
  | [] => []
  | c :: r =>
    if c = '%' then
      match r with
      | h1 :: h2 :: r' =>
        if isHex h1 && isHex h2 then UInt8.ofNat (hv h1 * 16 + hv h2) :: unpctNoPlus r'
        else 37 :: unpctNoPlus (h1 :: h2 :: r')
      | r => 37 :: unpctNoPlus r
    else String.utf8EncodeChar c ++ unpctNoPlus r

/-- With it, the space of `a b` comes back as `+` (bytes 97 32 98 serialize to `a+b`, which
this parser reads as 97 43 98). -/
theorem unpctNoPlus_breaks : unpctNoPlus (encBytes [97, 32, 98]) ≠ [97, 32, 98] := by decide

end Nav.Url
