import Std.Data.HashMap

/-!
# VP-B3: bitmap font faces, the GNU Unifont `.hex` loader, and the Ahem emulation face

* `Bitmap` : a glyph bitmap `cols` pixels wide and `nrows` pixels tall; bit
  `(nrows-1-i)*cols + (cols-1-j)` of `bits` is pixel (row i, column j), i.e. the `.hex`
  encoding read as one big number (row 0 first, most significant bit = leftmost pixel).
* `Face` : design pixel height `ps` (rows), design ascent `asc` (rows above the baseline), a
  code point → bitmap map, and the `notdef` bitmap drawn for code points the face does not
  cover.
* `loadHex` : total parser for the GNU Unifont `.hex` format (only the wanted code points are
  decoded) (`XXXX:HEX…` per line, 32 hex
  digits = 8×16, 64 hex digits = 16×16). Lines that are not of that shape are skipped and
  counted (defined result, never a crash). Fuel = input size + 1 lines, each line consumes at
  least one byte.
* `ahemFace` : the B2 Ahem metrics as a 5×5 bitmap face (ascent 4 rows = 0.8 em), used when
  `font-family` names Ahem, so the WPT Ahem tests keep their em squares.
-/

namespace Font

structure Bitmap where
  cols : Nat
  nrows : Nat
  bits : Nat
  deriving Repr, Inhabited, DecidableEq

def Bitmap.on (b : Bitmap) (i j : Nat) : Bool :=
  b.bits.testBit ((b.nrows - 1 - i) * b.cols + (b.cols - 1 - j))

structure Face where
  /-- design pixel height (rows of every bitmap) -/
  ps : Nat
  /-- design ascent (rows above the baseline) -/
  asc : Nat
  glyphs : Std.HashMap Nat Bitmap
  notdef : Bitmap
  name : String
  /-- every code point counts as covered (Ahem: unlisted code points are the full square) -/
  coversAll : Bool := false
  /-- malformed lines met among the wanted code points while loading -/
  bad : Nat := 0

/-- Look up a code point: the bitmap and whether the face covers it. -/
def Face.glyph (f : Face) (c : Char) : Bitmap × Bool :=
  match f.glyphs.get? c.toNat with
  | some b => (b, true)
  | none => (f.notdef, f.coversAll)

/-- Hollow box (the notdef glyph): `cols × nrows`, a 1-pixel frame inset by one row/column. -/
def hollowBox (cols nrows : Nat) : Bitmap :=
  let row (i : Nat) : Nat :=
    if i == 0 || i + 1 ≥ nrows then 0
    else if i == 1 || i + 2 == nrows then (2 ^ (cols - 2) - 1) * 2   -- full inner row
    else 2 ^ (cols - 2) + 2                                           -- two side pixels
  let bits := (List.range nrows).foldl (fun acc i => acc * 2 ^ cols + row i) 0
  { cols := cols, nrows := nrows, bits := bits }

/-! ## The `.hex` loader -/

def hexDigit (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else none

/-- Read hex digits from `i`: (value, digit count, next index). Structural on the fuel. -/
def hexRun (b : ByteArray) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, i, v, n => (v, n, i)
  | f+1, i, v, n =>
    if h : i < b.size then
      match hexDigit b[i] with
      | some d => hexRun b f (i + 1) (v * 16 + d) (n + 1)
      | none => (v, n, i)
    else (v, n, i)

/-- Index just past the next newline (or the end). Structural on the fuel. -/
def skipLine (b : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if h : i < b.size then
      if b[i] == 10 then i + 1 else skipLine b f (i + 1)
    else i

structure LoadAcc where
  glyphs : Std.HashMap Nat Bitmap := {}
  ok : Nat := 0
  bad : Nat := 0

/-- Parse one line starting at `i`: returns the accumulator and the start of the next line.
Only code points with `want cp` are decoded (the bitmap of any other line is skipped
unread); a wanted line whose bitmap is not 32 or 64 hex digits is counted as bad. -/
def hexLine (want : Nat → Bool) (b : ByteArray) (i : Nat) (acc : LoadAcc) : LoadAcc × Nat :=
  let (cp, nd, j) := hexRun b 8 i 0 0
  let nxt := skipLine b (b.size + 1) i
  let isColon := if h : j < b.size then b[j] == 58 else false
  if nd < 4 || !isColon then
    -- empty line or not `XXXX:` : blank lines are not counted as bad
    (if nxt == i + 1 || nxt == i then acc else { acc with bad := acc.bad + 1 }, nxt)
  else if !want cp then (acc, nxt)
  else
    let (v, nh, k) := hexRun b 64 (j + 1) 0 0
    let endOk := if h : k < b.size then b[k] == 10 || b[k] == 13 else true
    if (nh == 32 || nh == 64) && endOk then
      let cols := nh / 4
      ({ acc with glyphs := acc.glyphs.insert cp { cols := cols, nrows := 16, bits := v },
                  ok := acc.ok + 1 }, nxt)
    else ({ acc with bad := acc.bad + 1 }, nxt)

/-- All lines; structural on the fuel (input size + 1 lines suffices: each line consumes at
least one byte, and the loop stops if a line does not advance). -/
def hexLines (want : Nat → Bool) (b : ByteArray) : Nat → Nat → LoadAcc → LoadAcc
  | 0, _, acc => acc
  | f+1, i, acc =>
    if i < b.size then
      let (acc', nxt) := hexLine want b i acc
      if nxt ≤ i then acc' else hexLines want b f nxt acc'
    else acc

/-- Load GNU Unifont `.hex` files (contents as bytes; plane 0 file and plane 1-14 file),
decoding only the wanted code points. Design size 16 px, ascent 14 rows, descent 2 rows
(Unifont's BDF FONT_ASCENT/FONT_DESCENT). Returns the face and the counts of loaded and bad
lines. -/
def loadHex (want : Nat → Bool) (files : List ByteArray) : Face × Nat × Nat :=
  let acc := files.foldl (fun acc b => hexLines want b (b.size + 1) 0 acc) {}
  ({ ps := 16, asc := 14, glyphs := acc.glyphs, notdef := hollowBox 8 16, name := "GNU Unifont",
     bad := acc.bad }, acc.ok, acc.bad)

/-! ## Ahem emulation face (B2 metrics: 1 em squares, ascent 0.8 em) -/

def ahemFull : Bitmap := { cols := 5, nrows := 5, bits := 2 ^ 25 - 1 }
def ahemBlank : Bitmap := { cols := 5, nrows := 5, bits := 0 }
/-- 'p' : descent part only (bottom row). -/
def ahemDesc : Bitmap := { cols := 5, nrows := 5, bits := 2 ^ 5 - 1 }
/-- 'É' : ascent part only (top four rows). -/
def ahemAsc : Bitmap := { cols := 5, nrows := 5, bits := (2 ^ 20 - 1) * 2 ^ 5 }

/-- The Ahem face. Every code point is covered: space, tab and no-break space are blank, 'p' is
the descent block, 'É' the ascent block, everything else the full em square. -/
def ahemFace : Face :=
  { ps := 5, asc := 4,
    glyphs := ((({} : Std.HashMap Nat Bitmap).insert 0x20 ahemBlank).insert 0xA0 ahemBlank
      |>.insert 0x70 ahemDesc |>.insert 0xC9 ahemAsc),
    notdef := ahemFull, name := "Ahem (emulated)", coversAll := true }


end Font
