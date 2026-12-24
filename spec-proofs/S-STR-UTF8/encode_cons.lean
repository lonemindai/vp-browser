namespace VP.Utf8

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


theorem encode_cons (c : Nat) (cs : List Nat) : encode (c :: cs) = encode1 c ++ encode cs :=
 by
  induction cs
  all_goals simp [encode, encode1, width]
  <;> omega

end VP.Utf8
