/-
  VP-L3 bar 6 demo: decode a real PNG with the pure-Lean decoder and draw it, alpha-composited,
  into the page painted by the scratch/lean-browser-demo rasterizer (copied below verbatim,
  inside `namespace Raster`). Writes one PPM and one PNG (the PNG through `Png.encode`). All Lean;
  the only IO is reading the input and writing the outputs in `main`.
-/
import Png

namespace Raster
structure Color where
  r : UInt8
  g : UInt8
  b : UInt8

structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat

/-- A tiny page language: vertical blocks and horizontal rows (like CSS block / flex-row). -/
inductive Node where
  | block (c : Color) (minH : Nat) (pad : Nat) (kids : List Node)
  | row   (c : Color) (minH : Nat) (pad : Nat) (kids : List Node)

mutual
/-- Layout height of a node (CSS: content height, at least min-height). -/
def heightOf : Node → Nat
  | .block _ h p kids => max h (2 * p + sumHeights kids)
  | .row   _ h p kids => max h (2 * p + maxHeight kids)
def sumHeights : List Node → Nat
  | [] => 0
  | k :: ks => heightOf k + sumHeights ks
def maxHeight : List Node → Nat
  | [] => 0
  | k :: ks => max (heightOf k) (maxHeight ks)
end

mutual
/-- Paint a node into a display list of filled rectangles (painter's order). -/
def paint (x y w : Nat) : Node → List (Rect × Color)
  | .block c h p kids =>
      (⟨x, y, w, max h (2 * p + sumHeights kids)⟩, c) :: paintCol (x + p) (y + p) (w - 2 * p) kids
  | .row c h p kids =>
      let n := kids.length
      let gap := p
      let cw := (w - 2 * p - gap * (n - 1)) / (max n 1)
      (⟨x, y, w, max h (2 * p + maxHeight kids)⟩, c) :: paintRow (x + p) (y + p) cw gap kids
def paintCol (x y w : Nat) : List Node → List (Rect × Color)
  | [] => []
  | k :: ks => paint x y w k ++ paintCol x (y + heightOf k) w ks
def paintRow (x y cw gap : Nat) : List Node → List (Rect × Color)
  | [] => []
  | k :: ks => paint x y cw k ++ paintRow (x + cw + gap) y cw gap ks
end

/-- Rasterize one rectangle into the RGB buffer, clipped to the screen.
    `ByteArray.set!` updates in place because the buffer is uniquely referenced. -/
def fill (buf : ByteArray) (W H : Nat) (r : Rect) (c : Color) : ByteArray := Id.run do
  let mut b := buf
  for yy in [r.y : min (r.y + r.h) H] do
    for xx in [r.x : min (r.x + r.w) W] do
      let i := 3 * (yy * W + xx)
      b := ((b.set! i c.r).set! (i + 1) c.g).set! (i + 2) c.b
  return b

/-- A filled circle, to show per-pixel rasterization (not just boxes). -/
def disc (buf : ByteArray) (W H cx cy rad : Nat) (c : Color) : ByteArray := Id.run do
  let mut b := buf
  for yy in [cy - rad : min (cy + rad + 1) H] do
    for xx in [cx - rad : min (cx + rad + 1) W] do
      let dx := (Int.ofNat xx) - cx
      let dy := (Int.ofNat yy) - cy
      if dx * dx + dy * dy ≤ (rad * rad : Nat) then
        let i := 3 * (yy * W + xx)
        b := ((b.set! i c.r).set! (i + 1) c.g).set! (i + 2) c.b
  return b

def render (W H : Nat) (page : Node) : ByteArray :=
  let blank := ByteArray.mk (Array.replicate (3 * W * H) (255 : UInt8))
  let shot := (paint 0 0 W page).foldl (fun b (r, c) => fill b W H r c) blank
  disc shot W H (W - 70) 45 28 ⟨255, 200, 40⟩

-- Colours
def navy  : Color := ⟨24, 39, 71⟩
def sky   : Color := ⟨230, 240, 250⟩
def white : Color := ⟨255, 255, 255⟩
def teal  : Color := ⟨20, 150, 140⟩
def coral : Color := ⟨235, 100, 80⟩
def plum  : Color := ⟨120, 80, 170⟩
def grey  : Color := ⟨200, 205, 215⟩
def dark  : Color := ⟨60, 65, 80⟩

/-- The "web page": header, hero, three cards in a row, two text bars, footer. -/
def page : Node :=
  .block sky 0 0 [
    .block navy 90 0 [],
    .block sky 0 24 [
      .block white 120 16 [ .block grey 18 0 [], .block sky 10 0 [], .block grey 18 0 [] ],
      .block sky 20 0 [],
      .row sky 0 0 [
        .block teal 150 12 [ .block white 14 0 [] ],
        .block coral 150 12 [ .block white 14 0 [] ],
        .block plum 150 12 [ .block white 14 0 [] ] ],
      .block sky 20 0 [],
      .block grey 14 0 [], .block sky 10 0 [], .block grey 14 0 [] ],
    .block dark 50 0 [] ]

/-- A proof about the same code that runs: a node is always at least as tall as its padding. -/
theorem heightOf_ge_pad (c : Color) (h p : Nat) (kids : List Node) :
    2 * p ≤ heightOf (.block c h p kids) := by
  simp only [heightOf]; omega

/-- And never shorter than its declared min-height. -/
theorem heightOf_ge_min (c : Color) (h p : Nat) (kids : List Node) :
    h ≤ heightOf (.block c h p kids) := by
  simp only [heightOf]; omega

end Raster

open Raster in
/-- Alpha-composite an RGBA8 image onto the RGB page at (x0, y0), clipped. -/
def blit (rgb : ByteArray) (W H : Nat) (img : Png.Image) (x0 y0 : Nat) : ByteArray := Id.run do
  let mut b := rgb
  for yy in [0 : img.height] do
    for xx in [0 : img.width] do
      let X := x0 + xx
      let Y := y0 + yy
      if X < W ∧ Y < H then
        let s := 4 * (yy * img.width + xx)
        let a := (img.pixels.get! (s + 3)).toNat
        let d := 3 * (Y * W + X)
        for c in [0 : 3] do
          let sv := (img.pixels.get! (s + c)).toNat
          let dv := (b.get! (d + c)).toNat
          b := b.set! (d + c) ((sv * a + dv * (255 - a) + 127) / 255).toUInt8
  return b

def rgbToRgba (rgb : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity (4 * n)
  for i in [0 : n] do
    o := (((o.push (rgb.get! (3*i))).push (rgb.get! (3*i+1))).push (rgb.get! (3*i+2))).push 255
  return o

def main (args : List String) : IO UInt32 := do
  match args with
  | [inp, outPpm, outPng] =>
    let bs ← IO.FS.readBinFile inp
    match Png.decode bs with
    | .error e => IO.println s!"ERR {repr e}"; return 2
    | .ok img =>
      let W := 640
      let H := Raster.heightOf Raster.page
      let page := Raster.render W H Raster.page
      let shot := blit page W H img 40 (90 + 24 + 16 + 8)
      let shot := blit shot W H img (W - 40 - img.width) (90 + 24 + 16 + 8)
      IO.FS.writeBinFile outPpm (s!"P6\n{W} {H}\n255\n".toUTF8 ++ shot)
      IO.FS.writeBinFile outPng (Png.encode ⟨W, H, rgbToRgba shot (W * H)⟩)
      IO.println s!"OK page {W}x{H} with {img.width}x{img.height} image at x=40 and x={W - 40 - img.width}, y={90+24+16+8}"
      return 0
  | _ => IO.eprintln "usage: pngdemo IN.png OUT.ppm OUT.png"; return 1
