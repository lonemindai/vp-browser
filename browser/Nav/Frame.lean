import Shim.Wire
import Png.Decode
import Nav.Paint
import Shim.Raster

/-! VP-B5: one frame for `vp_draw`, with images.

`frame` clips the display list (`Nav.DItem`, page coordinates) to the viewport and returns
the 20-byte records plus a pixel pool. A rectangle is the VP-B4 record (`rgb < 2^24`). An
image is a record whose fifth field is `2^31 + off`: the C side blends the `w × h` RGBA block
at byte `off` of the pool onto the window at `(x, y)` (straight alpha,
`(s·a + d·(255−a) + 127) / 255`). The visible part of the image is cut out in Lean, so the
block is contiguous, `w·h·4` bytes.

Theorem `frame_records`: every record is non-empty and inside the viewport; it is either a
rectangle (`rgb < 2^24`) or an image whose field is in `[2^31, 2^32)` and whose block lies
inside the pool (`off + w·h·4 ≤ pool.size`). So the C bounds check on the pool never refuses
Lean's input. -/
namespace Nav
open Shim

/-- The visible part of an image cell `(x, y, w, h)` in the viewport `[0,W) × [sy, sy+H)`:
viewport position, size, and the first source column / row. -/
def clipImg (W H sy x y w h : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  let bw := min (x + w) W - x
  let y0 := max y sy
  let bh := min (y + h) (sy + H) - y0
  if x < W ∧ 0 < bw ∧ 0 < bh then some (x, y0 - sy, bw, bh, 0, y0 - y) else none

theorem clipImg_inside {W H sy x y w h vx vy bw bh sx sy0 : Nat}
    (hc : clipImg W H sy x y w h = some (vx, vy, bw, bh, sx, sy0)) :
    0 < bw ∧ 0 < bh ∧ vx + bw ≤ W ∧ vy + bh ≤ H := by
  simp only [clipImg] at hc
  split at hc
  · cases hc; omega
  · cases hc

/-- Rows `[sy0, sy0+bh)`, columns `[sx0, sx0+bw)` of an RGBA image of width `iw`, as one
contiguous block of exactly `bw·bh·4` bytes (a read outside the pixels gives 0). -/
def block (px : ByteArray) (iw sx0 sy0 bw bh : Nat) : ByteArray :=
  ⟨Array.ofFn (n := bw * bh * 4) fun i =>
    let j := i.val / 4
    Png.byteAt px (((sy0 + j / bw) * iw + sx0 + j % bw) * 4 + i.val % 4)⟩

theorem block_size (px : ByteArray) (iw sx0 sy0 bw bh : Nat) :
    (block px iw sx0 sy0 bw bh).size = bw * bh * 4 := by
  simp [block, ByteArray.size]

/-- Records and pool for a display list, starting from pool `pool`. Structural on the list. -/
def frameGo (W H sy : Nat) (imgs : Array Png.Image) : List DItem → ByteArray → List CRect × ByteArray
  | [], pool => ([], pool)
  | .rect x y w h c :: is, pool =>
    match clip W H sy x y w h c with
    | some r => let p := frameGo W H sy imgs is pool; (r :: p.1, p.2)
    | none => frameGo W H sy imgs is pool
  | .img x y w h k :: is, pool =>
    match imgs[k - 1]?, clipImg W H sy x y w h with
    | some im, some (vx, vy, bw, bh, sx0, sy0) =>
      if k ≠ 0 ∧ pool.size + bw * bh * 4 < 2^31 then
        let p := frameGo W H sy imgs is (pool ++ block im.pixels im.width sx0 sy0 bw bh)
        ({ x := vx, y := vy, w := bw, h := bh, rgb := 2^31 + pool.size } :: p.1, p.2)
      else frameGo W H sy imgs is pool
    | _, _ => frameGo W H sy imgs is pool

def frame (W H sy : Nat) (imgs : Array Png.Image) (ds : List DItem) : List CRect × ByteArray :=
  frameGo W H sy imgs ds ByteArray.empty

theorem frameGo_pool_grows (W H sy : Nat) (imgs : Array Png.Image) :
    ∀ (ds : List DItem) (pool : ByteArray), pool.size ≤ (frameGo W H sy imgs ds pool).2.size
  | [], pool => by simp [frameGo]
  | .rect x y w h c :: is, pool => by
    simp only [frameGo]
    split
    · exact frameGo_pool_grows W H sy imgs is pool
    · exact frameGo_pool_grows W H sy imgs is pool
  | .img x y w h k :: is, pool => by
    simp only [frameGo]
    split
    · rename_i im vx vy bw bh sx0 sy0 _ _
      split
      · have := frameGo_pool_grows W H sy imgs is (pool ++ block im.pixels im.width sx0 sy0 bw bh)
        simp only [ByteArray.size_append] at this
        dsimp only
        omega
      · exact frameGo_pool_grows W H sy imgs is pool
    · exact frameGo_pool_grows W H sy imgs is pool

/-- What a record of the frame is: inside the viewport, and either a rectangle or an image
whose pool block is in range. -/
def RecOK (W H : Nat) (pool : ByteArray) (r : CRect) : Prop :=
  0 < r.w ∧ 0 < r.h ∧ r.x + r.w ≤ W ∧ r.y + r.h ≤ H ∧
  (r.rgb < 2^24 ∨ (2^31 ≤ r.rgb ∧ r.rgb < 2^32 ∧ r.rgb - 2^31 + r.w * r.h * 4 ≤ pool.size))

theorem frameGo_records (W H sy : Nat) (imgs : Array Png.Image) :
    ∀ (ds : List DItem) (pool : ByteArray) (r : CRect),
      r ∈ (frameGo W H sy imgs ds pool).1 → RecOK W H (frameGo W H sy imgs ds pool).2 r
  | [], pool, r, hr => by simp [frameGo] at hr
  | .rect x y w h c :: is, pool, r, hr => by
    simp only [frameGo] at hr ⊢
    split at hr
    · rename_i r' hc
      simp only at hr ⊢
      rcases List.mem_cons.mp hr with h1 | h1
      · subst h1
        have := clip_inside hc
        refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, Or.inl this.2.2.2.2⟩
      · exact frameGo_records W H sy imgs is pool r h1
    · exact frameGo_records W H sy imgs is pool r hr
  | .img x y w h k :: is, pool, r, hr => by
    simp only [frameGo] at hr ⊢
    split at hr
    · rename_i im vx vy bw bh sx0 sy0 him hci
      split at hr
      · rename_i hk
        simp only at hr ⊢
        rw [ite_eq_left hk]
        rcases List.mem_cons.mp hr with h1 | h1
        · subst h1
          have hin := clipImg_inside hci
          have hg := frameGo_pool_grows W H sy imgs is (pool ++ block im.pixels im.width sx0 sy0 bw bh)
          simp only [ByteArray.size_append, block_size] at hg
          refine ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2, Or.inr ⟨?_, ?_, ?_⟩⟩ <;> dsimp only <;> omega
        · exact frameGo_records W H sy imgs is _ r h1
      · rename_i hk
        rw [ite_eq_right hk]
        exact frameGo_records W H sy imgs is pool r hr
    · exact frameGo_records W H sy imgs is pool r hr

/-- The frame's records, as the C side reads them: all inside the viewport; rectangles have
`rgb < 2^24`; images have the field in `[2^31, 2^32)` and a block inside the pool. -/
theorem frame_records (W H sy : Nat) (imgs : Array Png.Image) (ds : List DItem) (r : CRect)
    (hr : r ∈ (frame W H sy imgs ds).1) : RecOK W H (frame W H sy imgs ds).2 r :=
  frameGo_records W H sy imgs ds _ r hr

/-- With a viewport at most 16384 × 16384, every geometry field is at most 16384, so the C
guard that skips records with a field above 16384 never drops a record of the frame. -/
theorem frame_small (W H sy : Nat) (hW : W ≤ 16384) (hH : H ≤ 16384) (imgs : Array Png.Image)
    (ds : List DItem) (r : CRect) (hr : r ∈ (frame W H sy imgs ds).1) :
    r.x ≤ 16384 ∧ r.y ≤ 16384 ∧ r.w ≤ 16384 ∧ r.h ≤ 16384 := by
  have := frame_records W H sy imgs ds r hr
  unfold RecOK at this
  omega

/-! ## Lean reference frame with images (independent of `frame`, `clip` and `clipImg`) -/

def blend (s d a : Nat) : Nat := (s * a + d * (255 - a) + 127) / 255

/-- Blend image `im` with its top-left at page `(x, y)` into an RGB24 frame of the viewport
scrolled by `sy`, pixel by pixel, each pixel tested against the frame and the cell. -/
def rasterImg (W H sy : Nat) (buf : ByteArray) (x y w h : Nat) (im : Png.Image) : ByteArray := Id.run do
  let mut buf := buf
  for py in [max y sy : min (y + h) (sy + H)] do
    for px in [x : min (x + w) W] do
      if sy ≤ py ∧ py < sy + H ∧ px < W ∧ y ≤ py ∧ px ≥ x ∧ px - x < im.width ∧ py - y < im.height then
        let si := ((py - y) * im.width + (px - x)) * 4
        let a := (Png.byteAt im.pixels (si + 3)).toNat
        let i := 3 * ((py - sy) * W + px)
        for c in [0:3] do
          let s := (Png.byteAt im.pixels (si + c)).toNat
          let d := (buf.get! (i + c)).toNat
          buf := buf.set! (i + c) (UInt8.ofNat (blend s d a))
  return buf

def rasterItems (W H sy canvas : Nat) (imgs : Array Png.Image) (ds : List DItem) : ByteArray :=
  let bg := Shim.fillRect W H 0 (ByteArray.mk (Array.replicate (W * H * 3) 0)) 0 0 W H canvas
  ds.foldl (fun buf d => match d with
    | .rect x y w h c => Shim.fillRect W H sy buf x y w h c
    | .img x y w h k => match imgs[k - 1]? with
      | some im => rasterImg W H sy buf x y w h im
      | none => buf) bg

end Nav
