/-! VP-B4: the byte formats that cross the Lean/C boundary, written once on the Lean side.

* Draw commands: the VP-B3 display list (`Dom.Cmd.rect`, page coordinates) is clipped to the
  viewport here, in Lean, and sent as 20-byte records `x y w h rgb` (u32 little-endian).
  Theorem `clip_inside`: every record sent lies inside the `W × H` viewport and is non-empty.
  Theorem `encode_size`: the byte string is exactly 20 bytes per record (the C side refuses
  any other size). Theorem `rd32_le32`: the C decoder `rd32` (mirrored here) inverts the
  Lean encoder `le32` on every value below 2^32.
* Events: the C side returns a 16-byte record (plus UTF-8 bytes for text); `decode` turns it
  into the typed `Event`. `decode` is total: an empty record is "no event", a short record is
  `Event.malformed`. -/
namespace Shim

/-- A clipped rectangle in viewport coordinates. -/
structure CRect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  rgb : Nat
  deriving Repr, BEq, Inhabited

/-- Clip a page rectangle `(x, y, w, h)` to the viewport `[0,W) × [sy, sy+H)` and shift it
to viewport coordinates. `none` when nothing of it is visible. -/
def clip (W H sy x y w h rgb : Nat) : Option CRect :=
  let x0 := min x W
  let x1 := min (x + w) W
  let y0 := min (y - sy) H
  let y1 := min (y + h - sy) H
  if x0 < x1 ∧ y0 < y1 then some { x := x0, y := y0, w := x1 - x0, h := y1 - y0, rgb := rgb % 0x1000000 }
  else none

/-- Clip a whole display list, keeping paint order. -/
def clipAll (W H sy : Nat) : List (Nat × Nat × Nat × Nat × Nat) → List CRect
  | [] => []
  | (x, y, w, h, c) :: rs =>
    match clip W H sy x y w h c with
    | some r => r :: clipAll W H sy rs
    | none => clipAll W H sy rs

theorem clip_inside {W H sy x y w h c : Nat} {r : CRect} (hc : clip W H sy x y w h c = some r) :
    0 < r.w ∧ 0 < r.h ∧ r.x + r.w ≤ W ∧ r.y + r.h ≤ H ∧ r.rgb < 0x1000000 := by
  simp only [clip] at hc
  split at hc
  · rename_i hlt
    cases hc
    simp only
    refine ⟨by omega, by omega, by omega, by omega, Nat.mod_lt _ (by decide)⟩
  · cases hc

theorem clipAll_inside {W H sy : Nat} :
    ∀ (rs : List (Nat × Nat × Nat × Nat × Nat)) (r : CRect), r ∈ clipAll W H sy rs →
      0 < r.w ∧ 0 < r.h ∧ r.x + r.w ≤ W ∧ r.y + r.h ≤ H ∧ r.rgb < 0x1000000
  | [], r, hr => by simp [clipAll] at hr
  | (x, y, w, h, c) :: rs, r, hr => by
    unfold clipAll at hr
    split at hr
    · rename_i r' hc
      rcases List.mem_cons.mp hr with h1 | h1
      · subst h1; exact clip_inside hc
      · exact clipAll_inside rs r h1
    · exact clipAll_inside rs r hr

/-- Every geometry field the C side reads is at most 16384 when the viewport is at most 16384
wide and tall, so the C guard `> 16384` never drops a record this encoder sends; the colour
fits in 24 bits. -/
theorem clipAll_small {W H sy : Nat} (hW : W ≤ 16384) (hH : H ≤ 16384)
    (rs : List (Nat × Nat × Nat × Nat × Nat)) (r : CRect) (hr : r ∈ clipAll W H sy rs) :
    r.x ≤ 16384 ∧ r.y ≤ 16384 ∧ r.w ≤ 16384 ∧ r.h ≤ 16384 ∧ r.rgb < 2^24 := by
  have := clipAll_inside rs r hr
  omega

/-- Little-endian u32 (the value is taken mod 2^32). -/
def le32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)]

/-- The C shim's `rd32`, mirrored. -/
def rd32L (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

theorem rd32_le32 (n : Nat) (hn : n < 2^32) :
    match le32 n with
    | [b0, b1, b2, b3] => rd32L b0 b1 b2 b3 = n
    | _ => False := by
  simp only [le32, rd32L, UInt8.toNat_ofNat']
  omega

def recBytes (r : CRect) : List UInt8 :=
  le32 r.x ++ le32 r.y ++ le32 r.w ++ le32 r.h ++ le32 r.rgb

theorem recBytes_length (r : CRect) : (recBytes r).length = 20 := by
  simp [recBytes, le32]

def encodeL : List CRect → List UInt8
  | [] => []
  | r :: rs => recBytes r ++ encodeL rs

theorem encodeL_length : ∀ rs : List CRect, (encodeL rs).length = 20 * rs.length
  | [] => rfl
  | r :: rs => by simp [encodeL, recBytes_length, encodeL_length rs]; omega

/-- The byte string `vp_draw` receives. -/
def encode (rs : List CRect) : ByteArray := ⟨(encodeL rs).toArray⟩

theorem encode_size (rs : List CRect) : (encode rs).size = 20 * rs.length := by
  simp [encode, ByteArray.size, encodeL_length]

/-! ## Events -/

/-- Input events as Lean sees them. Coordinates are window pixels; `sym` is the SDL keycode
(printable keys are their ASCII code); `mods` the SDL modifier mask; buttons 1 left,
2 middle, 3 right. -/
inductive Event where
  | keyDown (sym : Nat) (mods : Nat)
  | keyUp (sym : Nat) (mods : Nat)
  | text (s : String)
  | motion (x y : Int)
  | buttonDown (button : Nat) (x y : Int)
  | buttonUp (button : Nat) (x y : Int)
  | wheel (dx dy : Int)
  | quit
  | other (sdlType : Nat)
  | malformed (size : Nat)
  deriving Repr, BEq, Inhabited

/-- Name of each event kind (for logs and for the per-kind checks). -/
def Event.kind : Event → String
  | .keyDown .. => "keyDown" | .keyUp .. => "keyUp" | .text .. => "text"
  | .motion .. => "motion" | .buttonDown .. => "buttonDown" | .buttonUp .. => "buttonUp"
  | .wheel .. => "wheel" | .quit => "quit" | .other .. => "other" | .malformed .. => "malformed"

def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

def u32At (b : ByteArray) (i : Nat) : Nat :=
  rd32L (byteAt b i) (byteAt b (i+1)) (byteAt b (i+2)) (byteAt b (i+3))

/-- Two's-complement i32. -/
def i32 (n : Nat) : Int := if n < 2^31 then (n : Int) else (n : Int) - 2^32

/-- Decode one record from `vp_next`. `none`: no event arrived before the timeout. -/
def decode (b : ByteArray) : Option Event :=
  if b.size = 0 then none
  else if b.size < 16 then some (.malformed b.size)
  else
    let kind := (byteAt b 0).toNat
    let button := (byteAt b 1).toNat
    let mods := (byteAt b 2).toNat + 256 * (byteAt b 3).toNat
    let a := u32At b 4
    let x := i32 (u32At b 8)
    let y := i32 (u32At b 12)
    some <| match kind with
      | 1 => .keyDown a mods
      | 2 => .keyUp a mods
      | 3 => .text ((String.fromUTF8? (b.extract 16 b.size)).getD "�")
      | 4 => .motion x y
      | 5 => .buttonDown button x y
      | 6 => .buttonUp button x y
      | 7 => .wheel x y
      | 8 => .quit
      | _ => .other a

end Shim
