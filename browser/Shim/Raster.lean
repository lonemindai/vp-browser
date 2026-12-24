/-! VP-B4: the Lean-rendered reference frame. Rasterizes a VP-B3 display list (page
coordinates, before `Shim.clip`) into packed RGB24 rows of a `W × H` viewport scrolled by
`sy`, pixel by pixel with its own bounds test. It shares no code with `Shim.clip`, so the
pixel check compares two independent paths: Lean `clip` + C/SDL fill, against this. -/
namespace Shim

/-- Fill one page rectangle into the frame. Only rows `max y sy ≤ py < min (y+h) (sy+H)` and
columns `x ≤ px < min (x+w) W` are visited (so a huge rectangle costs at most one frame), and
each pixel is tested again against the frame before it is written. -/
def fillRect (W H sy : Nat) (buf : ByteArray) (x y w h rgb : Nat) : ByteArray := Id.run do
  let r := UInt8.ofNat (rgb / 65536 % 256)
  let g := UInt8.ofNat (rgb / 256 % 256)
  let b := UInt8.ofNat (rgb % 256)
  let mut buf := buf
  for py in [max y sy : min (y + h) (sy + H)] do
    for px in [x : min (x + w) W] do
      if sy ≤ py ∧ py < sy + H ∧ px < W ∧ y ≤ py ∧ py < y + h ∧ x ≤ px ∧ px < x + w then
        let i := 3 * ((py - sy) * W + px)
        buf := (buf.set! i r).set! (i + 1) g |>.set! (i + 2) b
  return buf

/-- The reference frame: `canvas` everywhere, then each rectangle in paint order. -/
def raster (W H sy canvas : Nat) (rs : List (Nat × Nat × Nat × Nat × Nat)) : ByteArray :=
  let bg := fillRect W H 0 (ByteArray.mk (Array.replicate (W * H * 3) 0)) 0 0 W H canvas
  rs.foldl (fun buf (x, y, w, h, c) => fillRect W H sy buf x y w h c) bg

/-- Binary PPM (P6) of an RGB24 frame. -/
def ppm (W H : Nat) (px : ByteArray) : ByteArray :=
  (s!"P6\n{W} {H}\n255\n").toUTF8 ++ px

end Shim
