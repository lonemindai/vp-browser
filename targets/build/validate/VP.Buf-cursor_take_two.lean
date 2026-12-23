namespace VP.Buf

/-- Big-endian (network order) 16-bit write. -/
def putU16 (n : Nat) : List Nat := [n / 256 % 256, n % 256]

def getU16 : List Nat → Option (Nat × List Nat)
  | a :: b :: r => some (a * 256 + b, r)
  | _ => none

/-- Big-endian 32-bit write. -/
def putU32 (n : Nat) : List Nat := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]

def getU32 : List Nat → Option (Nat × List Nat)
  | a :: b :: c :: d :: r => some (((a * 256 + b) * 256 + c) * 256 + d, r)
  | _ => none

/-- Little-endian 32-bit read (the shim's wire format). -/
def getLE32 : List Nat → Option (Nat × List Nat)
  | a :: b :: c :: d :: r => some (a + 256 * (b + 256 * (c + 256 * d)), r)
  | _ => none

def putLE32 (n : Nat) : List Nat := [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

def slice (b : List Nat) (off len : Nat) : List Nat := (b.drop off).take len

/-- A buffer is well formed when every element is a byte. -/
def Bytes (b : List Nat) : Prop := ∀ x ∈ b, x < 256

/-- Read cursor: a buffer and a position; `take n` returns the next n bytes if available. -/
structure Cursor where
  buf : List Nat
  pos : Nat

def Cursor.take (c : Cursor) (n : Nat) : Option (List Nat × Cursor) :=
  if c.pos + n ≤ c.buf.length then some (slice c.buf c.pos n, ⟨c.buf, c.pos + n⟩) else none

def Cursor.remaining (c : Cursor) : Nat := c.buf.length - c.pos


theorem cursor_take_two (c c1 c2 : Cursor) (m n : Nat) (o1 o2 : List Nat)
    (h1 : c.take m = some (o1, c1)) (h2 : c1.take n = some (o2, c2)) :
    c.take (m + n) = some (o1 ++ o2, c2) :=
  by sorry

end VP.Buf
