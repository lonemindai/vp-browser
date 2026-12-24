import Png.Decode

/-! VP-B6: nearest-neighbour image scaling, in Lean.

Rule (centre sampling, exact integers): output pixel `(i, j)` of a `w × h` image scaled from a
`W × H` image is source pixel `(sx w W i, sx h H j)` with
`sx w W i = ((2i+1)·W) / (2w)` (floor), i.e. the source pixel under the centre of the output
pixel. Theorems: `scaleNN_size` (the output has exactly `w·h·4` bytes), `sx_lt` (every sample
index is inside the source when `i < w`), `scaleNN_px` (each output byte is the stated source
byte), `scaleNN_id` (scaling to the same size reproduces the source pixels). -/
namespace Nav

def sx (w W i : Nat) : Nat := ((2 * i + 1) * W) / (2 * w)

theorem sx_lt {w W i : Nat} (hi : i < w) (hW : 0 < W) : sx w W i < W := by
  unfold sx
  apply Nat.div_lt_of_lt_mul
  have h1 : 2 * i + 1 < 2 * w := by omega
  have := Nat.mul_lt_mul_of_pos_right h1 hW
  exact this

theorem sx_same {w i : Nat} (hi : i < w) : sx w w i = i := by
  unfold sx
  have h2 : (2 * i + 1) * w = w + 2 * w * i := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm i w, ← Nat.mul_assoc, Nat.add_comm]
  rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  simp

/-- Scale an RGBA image to `w × h` by nearest neighbour (rule above). -/
def scaleNN (im : Png.Image) (w h : Nat) : Png.Image :=
  ⟨w, h, ⟨Array.ofFn (n := w * h * 4) fun k =>
    let p := k.val / 4
    Png.byteAt im.pixels ((sx h im.height (p / w) * im.width + sx w im.width (p % w)) * 4 + k.val % 4)⟩⟩

theorem scaleNN_size (im : Png.Image) (w h : Nat) : (scaleNN im w h).pixels.size = w * h * 4 := by
  simp [scaleNN, ByteArray.size]

/-- Byte `c` of output pixel `(i, j)` is byte `c` of source pixel `(sx w W i, sx h H j)`. -/
theorem scaleNN_px (im : Png.Image) (w h i j c : Nat) (hi : i < w) (hj : j < h) (hc : c < 4) :
    Png.byteAt (scaleNN im w h).pixels ((j * w + i) * 4 + c) =
    Png.byteAt im.pixels ((sx h im.height j * im.width + sx w im.width i) * 4 + c) := by
  have hk : (j * w + i) * 4 + c < w * h * 4 := by
    have h1 : j * w + i < (j + 1) * w := by rw [Nat.succ_mul]; omega
    have h2 : (j + 1) * w ≤ h * w := Nat.mul_le_mul_right _ hj
    have : j * w + i < w * h := by rw [Nat.mul_comm w h]; omega
    omega
  have hp : ((j * w + i) * 4 + c) / 4 = j * w + i := by omega
  have hq : (j * w + i) / w = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi]; simp
  have hr : (j * w + i) % w = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hm : ((j * w + i) * 4 + c) % 4 = c := by omega
  have hk' : (j * w + i) * 4 + c < (scaleNN im w h).pixels.size := by rw [scaleNN_size]; exact hk
  simp only [Png.byteAt]
  rw [getElem?_pos (scaleNN im w h).pixels _ hk', Option.getD_some]
  simp only [scaleNN, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
  rw [hp, hq, hr, hm]
  rfl

/-- Scaling to the image's own size copies every pixel. -/
theorem scaleNN_id (im : Png.Image) (i j c : Nat) (hi : i < im.width) (hj : j < im.height)
    (hc : c < 4) :
    Png.byteAt (scaleNN im im.width im.height).pixels ((j * im.width + i) * 4 + c) =
    Png.byteAt im.pixels ((j * im.width + i) * 4 + c) := by
  rw [scaleNN_px im _ _ i j c hi hj hc, sx_same hi, sx_same hj]

end Nav
