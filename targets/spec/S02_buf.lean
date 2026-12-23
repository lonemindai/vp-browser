--@ns VP.Buf
--@component S-BUF-BYTES | substrate/buffers: byte buffers, network-order integers, slices, read cursor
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

--@thm putU16_bytes
theorem putU16_bytes (n : Nat) : Bytes (putU16 n)
--@thm putU32_bytes
theorem putU32_bytes (n : Nat) : Bytes (putU32 n)
--@thm putU16_length
theorem putU16_length (n : Nat) : (putU16 n).length = 2
--@thm getU16_putU16
theorem getU16_putU16 (n : Nat) (r : List Nat) (h : n < 65536) : getU16 (putU16 n ++ r) = some (n, r)
--@thm getU32_putU32
theorem getU32_putU32 (n : Nat) (r : List Nat) (h : n < 4294967296) : getU32 (putU32 n ++ r) = some (n, r)
--@thm getLE32_putLE32
theorem getLE32_putLE32 (n : Nat) (r : List Nat) (h : n < 4294967296) : getLE32 (putLE32 n ++ r) = some (n, r)
--@thm getU16_lt
theorem getU16_lt (b r : List Nat) (n : Nat) (hb : Bytes b) (h : getU16 b = some (n, r)) : n < 65536
--@thm getU32_rest
theorem getU32_rest (b r : List Nat) (n : Nat) (h : getU32 b = some (n, r)) : r.length + 4 = b.length
--@thm slice_length
theorem slice_length (b : List Nat) (off len : Nat) : (slice b off len).length = min len (b.length - off)
--@thm slice_append_left
theorem slice_append_left (a c : List Nat) (off len : Nat) (h : off + len ≤ a.length) :
    slice (a ++ c) off len = slice a off len
--@thm slice_append_right
theorem slice_append_right (a c : List Nat) (off len : Nat) :
    slice (a ++ c) (a.length + off) len = slice c off len
--@thm slice_all
theorem slice_all (b : List Nat) : slice b 0 b.length = b
--@thm slice_bytes
theorem slice_bytes (b : List Nat) (off len : Nat) (h : Bytes b) : Bytes (slice b off len)
--@thm cursor_take_length
theorem cursor_take_length (c c' : Cursor) (n : Nat) (out : List Nat) (h : c.take n = some (out, c')) :
    out.length = n
--@thm cursor_take_remaining
theorem cursor_take_remaining (c c' : Cursor) (n : Nat) (out : List Nat) (h : c.take n = some (out, c')) :
    c'.remaining + n = c.remaining
--@thm cursor_take_two
theorem cursor_take_two (c c1 c2 : Cursor) (m n : Nat) (o1 o2 : List Nat)
    (h1 : c.take m = some (o1, c1)) (h2 : c1.take n = some (o2, c2)) :
    c.take (m + n) = some (o1 ++ o2, c2)
--@test
#guard getU16 (putU16 513 ++ [9]) = some (513, [9])
#guard getU32 (putU32 3735928559 ++ []) = some (3735928559, [])
#guard getLE32 (putLE32 305419896) = some (305419896, [])
#guard slice [1,2,3,4,5] 1 3 = [2,3,4]
#guard (Cursor.take ⟨[1,2,3,4,5], 1⟩ 2).map (·.1) = some [2,3]
