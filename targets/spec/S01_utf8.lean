--@ns VP.Utf8
--@component S-STR-UTF8 | substrate/strings: UTF-8 encoder and decoder over code points (bytes as Nat)
/-- A Unicode scalar value: below 0x110000 and not a surrogate. -/
def Scalar (c : Nat) : Prop := c < 0x110000 ∧ ¬ (0xD800 ≤ c ∧ c < 0xE000)

/-- UTF-8 encoding of one code point (RFC 3629 table). -/
def encode1 (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

def encode (cs : List Nat) : List Nat := cs.flatMap encode1

/-- A continuation byte 10xxxxxx. -/
def cont (b : Nat) : Bool := 0x80 ≤ b && b < 0xC0

/-- UTF-8 decoding (structure only: lead byte class and continuation bytes). -/
def decode : List Nat → Option (List Nat)
  | [] => some []
  | b :: rest =>
    if b < 0x80 then (decode rest).map (b :: ·)
    else if 0xC0 ≤ b ∧ b < 0xE0 then
      match rest with
      | b1 :: r => if cont b1 then (decode r).map (((b - 0xC0) * 64 + (b1 - 0x80)) :: ·) else none
      | _ => none
    else if 0xE0 ≤ b ∧ b < 0xF0 then
      match rest with
      | b1 :: b2 :: r =>
        if cont b1 && cont b2 then (decode r).map (((b - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) :: ·) else none
      | _ => none
    else if 0xF0 ≤ b ∧ b < 0xF8 then
      match rest with
      | b1 :: b2 :: b3 :: r =>
        if cont b1 && cont b2 && cont b3 then
          (decode r).map (((b - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) :: ·)
        else none
      | _ => none
    else none

/-- Number of bytes the encoder uses for a code point. -/
def width (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4

--@thm encode1_length
theorem encode1_length (c : Nat) : (encode1 c).length = width c
--@thm width_pos
theorem width_pos (c : Nat) : 1 ≤ width c ∧ width c ≤ 4
--@thm encode1_ascii
theorem encode1_ascii (c : Nat) (h : c < 0x80) : encode1 c = [c]
--@thm encode_nil
theorem encode_nil : encode [] = []
--@thm encode_append
theorem encode_append (a b : List Nat) : encode (a ++ b) = encode a ++ encode b
--@thm encode_cons
theorem encode_cons (c : Nat) (cs : List Nat) : encode (c :: cs) = encode1 c ++ encode cs
--@thm encode_ascii_id
theorem encode_ascii_id (cs : List Nat) (h : ∀ c ∈ cs, c < 0x80) : encode cs = cs
--@thm encode_length_ge
theorem encode_length_ge (cs : List Nat) : cs.length ≤ (encode cs).length
--@thm encode1_bytes
theorem encode1_bytes (c : Nat) (h : Scalar c) : ∀ b ∈ encode1 c, b < 256
--@thm encode1_lead_not_cont
theorem encode1_lead_not_cont (c : Nat) (h : Scalar c) : cont ((encode1 c).headD 0) = false
--@thm decode_nil
theorem decode_nil : decode [] = some []
--@thm decode_ascii
theorem decode_ascii (bs : List Nat) (h : ∀ b ∈ bs, b < 0x80) : decode bs = some bs
--@thm decode_lone_cont
theorem decode_lone_cont (b : Nat) (rest : List Nat) (h : cont b = true) : decode (b :: rest) = none
--@thm decode_encode1
theorem decode_encode1 (c : Nat) (rest : List Nat) (h : Scalar c) :
    decode (encode1 c ++ rest) = (decode rest).map (c :: ·)
--@thm decode_encode
theorem decode_encode (cs : List Nat) (h : ∀ c ∈ cs, Scalar c) : decode (encode cs) = some cs
--@thm encode_injective
theorem encode_injective (a b : List Nat) (ha : ∀ c ∈ a, Scalar c) (hb : ∀ c ∈ b, Scalar c)
    (h : encode a = encode b) : a = b
--@test
#guard encode [0x41, 0xE9, 0x4E2D, 0x1F600] = [0x41, 0xC3, 0xA9, 0xE4, 0xB8, 0xAD, 0xF0, 0x9F, 0x98, 0x80]
#guard decode (encode [0x41, 0xE9, 0x4E2D, 0x1F600, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF]) = some [0x41, 0xE9, 0x4E2D, 0x1F600, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF]
#guard decode [0x80] = none
#guard (List.range 3000).all (fun c => decode (encode1 c) == some [c])
#guard (List.range 3000).all (fun c => (encode1 c).length == width c)
#guard decode (encode1 0x10FFFF ++ [0x41]) = some [0x10FFFF, 0x41]
