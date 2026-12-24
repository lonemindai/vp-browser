/-
  VP-L3 bar 3: `decode (encodeStored img) = ok img` for every RGBA8 image within the caps.
  VP-L3 F1: `decode (encode img) = ok img` for the dynamic-Huffman encoder (`decode_encode`).
-/
import Png.DynZlib

namespace Png

@[simp] theorem size_mk5 (a b c d e : UInt8) : (ByteArray.mk #[a, b, c, d, e]).size = 5 := rfl

theorem length_rowList (px : ByteArray) (rb : Nat) : ∀ k y, (rowList px rb k y).length = k := by
  intro k; induction k with
  | zero => intro y; rfl
  | succ k ih => intro y; simp [rowList, ih]

theorem size_ihdrData (w h : Nat) : (ihdrData w h).size = 13 := by
  simp [ihdrData, ByteArray.size_append, size_be32]

theorem parseIHDR_ihdr (caps : Caps) (w h : Nat) (hw1 : 1 ≤ w) (hh1 : 1 ≤ h)
    (hw : w ≤ caps.maxDim) (hh : h ≤ caps.maxDim) (hwh : w * h ≤ caps.maxPixels)
    (hw2 : w < 2147483648) (hh2 : h < 2147483648) :
    parseIHDR caps (ihdrData w h) = .ok ⟨w, h, 8, 6, 0⟩ := by
  have hu0 : u32 (ihdrData w h) 0 = w := by
    unfold ihdrData; rw [ByteArray.append_assoc, u32_head _ _ (size_be32 _), u32_be32 _ (by omega)]
  have hu4 : u32 (ihdrData w h) 4 = h := by
    unfold ihdrData; rw [ByteArray.append_assoc]
    have := u32_append_right (be32 w) (be32 h ++ ByteArray.mk #[8, 6, 0, 0, 0]) 0
    rw [size_be32, Nat.add_zero] at this
    rw [this, u32_head _ _ (size_be32 _), u32_be32 _ (by omega)]
  have hb : ∀ j, j < 5 → byteAt (ihdrData w h) (8 + j) = byteAt (ByteArray.mk #[8, 6, 0, 0, 0]) j := by
    intro j _
    unfold ihdrData
    exact byteAt_at' _ _ _ j (by simp [ByteArray.size_append, size_be32])
  have b8 : byteAt (ihdrData w h) 8 = 8 := hb 0 (by decide)
  have b9 : byteAt (ihdrData w h) 9 = 6 := hb 1 (by decide)
  have b10 : byteAt (ihdrData w h) 10 = 0 := hb 2 (by decide)
  have b11 : byteAt (ihdrData w h) 11 = 0 := hb 3 (by decide)
  have b12 : byteAt (ihdrData w h) 12 = 0 := hb 4 (by decide)
  unfold parseIHDR
  simp only [size_ihdrData, hu0, hu4, b8, b9, b10, b11, b12]
  rw [ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

theorem sigOk_pre (X : ByteArray) : sigOk (pngSig ++ X) = true := by
  unfold sigOk
  simp only [byteAt_append_left (a := pngSig) (b := X) (show 0 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 1 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 2 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 3 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 4 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 5 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 6 < pngSig.size by decide),
    byteAt_append_left (a := pngSig) (b := X) (show 7 < pngSig.size by decide)]
  rfl

theorem chunkLoop_next (caps : Caps) (bs : ByteArray) (f p : Nat) (st : PState) (p' : Nat) (st' : PState)
    (h : chunkStep caps bs p st = .ok (.inr (p', st'))) :
    chunkLoop caps bs (f+1) p st = chunkLoop caps bs f p' st' := by
  rw [chunkLoop, h]

theorem chunkLoop_end (caps : Caps) (bs : ByteArray) (f p : Nat) (st st' : PState)
    (h : chunkStep caps bs p st = .ok (.inl st')) :
    chunkLoop caps bs (f+1) p st = .ok st' := by
  rw [chunkLoop, h]

theorem rawSize_rgba8 (w h : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    rawSize ⟨w, h, 8, 6, 0⟩ = h * (1 + w * 4) := by
  have hw' : 0 < w := hw
  have hh' : 0 < h := hh
  have hr : (w * 4 * 8 + 7) / 8 = w * 4 := by omega
  simp [rawSize, passes, passRaw, passDim, rowBytes, channels, hw', hh']
  rw [ite_eq_right (by omega), hr]

theorem handleChunk_ihdr (caps : Caps) (st : PState) (d : ByteArray) (hs : st.hdr = none) :
    handleChunk caps st tyIHDR d =
      match parseIHDR caps d with
      | .error e => .error e
      | .ok h => .ok { st with hdr := some h } := by
  unfold handleChunk
  rw [ite_eq_left rfl, hs]
  rfl

theorem handleChunk_idat (caps : Caps) (st : PState) (d : ByteArray) (H : Header) (hs : st.hdr = some H) :
    handleChunk caps st tyIDAT d = .ok { st with idat := st.idat ++ d } := by
  unfold handleChunk
  rw [ite_eq_right (by decide), hs]
  simp only [ite_true]

theorem toRGBA_rgba8 (w h pw ph : Nat) (b : ByteArray) (p t : Option ByteArray) :
    toRGBA ⟨w, h, 8, 6, 0⟩ p t b pw ph = .ok b := by
  unfold toRGBA; rw [ite_eq_left ⟨rfl, rfl⟩]

/-! ## Stored pieces: at most 65535 bytes each, concatenating back to the input -/

theorem length_splitStored (X : ByteArray) : ∀ f i, (splitStored X f i).length ≤ f := by
  intro f; induction f with
  | zero => intro i; simp [splitStored]
  | succ f ih =>
    intro i; unfold splitStored
    split
    · simp only [List.length_cons]; have := ih (min (i + 65535) X.size); omega
    · simp

theorem splitStored_small (X : ByteArray) : ∀ f i, ∀ r ∈ splitStored X f i, r.size < 65536 := by
  intro f; induction f with
  | zero => intro i r hr; simp [splitStored] at hr
  | succ f ih =>
    intro i r hr; unfold splitStored at hr
    split at hr
    · rcases List.mem_cons.mp hr with h | h
      · rw [h, ByteArray.size_extract]; omega
      · exact ih _ r h
    · simp at hr

theorem cat_splitStored (X : ByteArray) : ∀ f i, X.size ≤ i + f * 65535 →
    cat (splitStored X f i) = X.extract i X.size := by
  intro f; induction f with
  | zero =>
    intro i hi
    simp only [splitStored, cat]
    exact (ByteArray.extract_eq_empty_iff.mpr (by omega)).symm
  | succ f ih =>
    intro i hi; unfold splitStored
    split
    · rename_i hlt
      simp only [cat]
      rw [ih _ (by simp only [Nat.add_mul, Nat.one_mul] at hi; omega), ByteArray.extract_append_extract,
        Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    · simp only [cat]
      exact (ByteArray.extract_eq_empty_iff.mpr (by omega)).symm

theorem cat_storedPieces (X : ByteArray) : cat (storedPieces X) = X := by
  unfold storedPieces
  rw [cat_splitStored X _ 0 (by omega), ByteArray.extract_zero_size]

theorem storedPieces_small (X : ByteArray) : ∀ r ∈ storedPieces X, r.size < 65536 :=
  splitStored_small X _ 0

theorem length_storedPieces (X : ByteArray) : (storedPieces X).length ≤ X.size / 65535 + 1 :=
  length_splitStored X _ 0

/-- **Round trip for any IDAT payload.** For an RGBA8 image whose sides are 1..maxDim, with
    `w*h ≤ maxPixels`, raw size `h*(1+4w) ≤ maxInflated ≤ 2^29` and exactly `w*h*4` pixel bytes,
    a PNG whose single IDAT chunk holds any zlib stream `D2` (non-empty, under 2^31 bytes) that
    the decoder inflates to the filter-0 scanlines decodes to the image. Both encoders
    (stored and dynamic Huffman) are instances. -/
theorem decodeWith_payload (caps : Caps) (w h : Nat) (px D2 : ByteArray)
    (hw1 : 1 ≤ w) (hh1 : 1 ≤ h) (hw : w ≤ caps.maxDim) (hh : h ≤ caps.maxDim)
    (hwh : w * h ≤ caps.maxPixels)
    (hinf : h * (1 + w * 4) ≤ caps.maxInflated) (hcap : caps.maxInflated ≤ 2^29)
    (hpx : px.size = w * h * 4)
    (hD0 : D2.size ≠ 0) (hD31 : D2.size < 2147483648)
    (hz : zlibDecompress D2 (h * (1 + w * 4)) = .ok (cat (rowList px (w * 4) h 0))) :
    decodeWith caps (pngSig ++ chunk tyIHDRb (ihdrData w h) ++ chunk tyIDATb D2 ++ chunk tyIENDb ByteArray.empty)
      = .ok ⟨w, h, px⟩ := by
  -- arithmetic facts, with `h*w` as the only product atom
  have e1 : h * (1 + w * 4) = h * w * 4 + h := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_comm]
  have e2 : h * (w * 4 + 1) = h * w * 4 + h := by rw [Nat.add_comm (w * 4), e1]
  have e3 : (0 + h) * (w * 4) = h * w * 4 := by rw [Nat.zero_add, ← Nat.mul_assoc]
  have e4 : w * h * 4 = h * w * 4 := by rw [Nat.mul_comm w h]
  have hhw : h ≤ h * w := Nat.le_mul_of_pos_right h hw1
  have hww : w ≤ h * w := by have := Nat.mul_le_mul_right w hh1; simpa using this
  have hcap' : caps.maxInflated ≤ 536870912 := hcap
  generalize hrows : rowList px (w * 4) h 0 = rows at hz
  have hbound : (0 + h) * (w * 4) ≤ px.size := by rw [e3, hpx, e4]; exact Nat.le_refl _
  have hcat : (cat rows).size = h * w * 4 + h := by
    rw [← hrows, size_cat_rowList px (w * 4) h 0 hbound, Nat.mul_comm h, ← e2, Nat.mul_comm]
  generalize hD1 : ihdrData w h = D1
  have hD1s : D1.size = 13 := by rw [← hD1, size_ihdrData]
  let H : Header := ⟨w, h, 8, 6, 0⟩
  let st0 : PState := ⟨none, none, none, ByteArray.empty⟩
  let st1 : PState := ⟨some H, none, none, ByteArray.empty⟩
  let st2 : PState := ⟨some H, none, none, ByteArray.empty ++ D2⟩
  generalize hbs : pngSig ++ chunk tyIHDRb D1 ++ chunk tyIDATb D2 ++ chunk tyIENDb ByteArray.empty = bs
  have hbs' : bs = pngSig ++ chunk tyIHDRb D1 ++ chunk tyIDATb D2 ++ chunk tyIENDb ByteArray.empty := hbs.symm
  have hbsz : bs.size = 8 + (12 + 13) + (12 + D2.size) + 12 := by
    rw [hbs']; simp [ByteArray.size_append, size_chunk _ _ (show tyIHDRb.size = 4 from rfl),
      size_chunk _ _ (show tyIDATb.size = 4 from rfl), size_chunk _ _ (show tyIENDb.size = 4 from rfl), hD1s, show pngSig.size = 8 from rfl]
    try omega
  have hsig : sigOk bs = true := by
    rw [hbs', ByteArray.append_assoc, ByteArray.append_assoc]; exact sigOk_pre _
  -- the three chunks
  have s1 : chunkStep caps bs 8 st0 = .ok (.inr (33, st1)) := by
    rw [chunkStep_chunk caps bs pngSig tyIHDRb D1 (chunk tyIDATb D2 ++ chunk tyIENDb ByteArray.empty) st0 8
      (by rw [hbs']; simp [ByteArray.append_assoc]) rfl rfl (by omega)]
    rw [show u32 tyIHDRb 0 = tyIHDR from rfl, ite_eq_right (by decide)]
    rw [handleChunk_ihdr caps st0 _ rfl, ← hD1, parseIHDR_ihdr caps w h hw1 hh1 hw hh hwh (by omega) (by omega), size_ihdrData]
    rfl
  have s2 : chunkStep caps bs 33 st1 = .ok (.inr (45 + D2.size, st2)) := by
    rw [chunkStep_chunk caps bs (pngSig ++ chunk tyIHDRb D1) tyIDATb D2 (chunk tyIENDb ByteArray.empty) st1 33
      (by rw [hbs']) (by simp [ByteArray.size_append, size_chunk _ _ (show tyIHDRb.size = 4 from rfl), hD1s, show pngSig.size = 8 from rfl])
      rfl hD31]
    rw [show u32 tyIDATb 0 = tyIDAT from rfl, ite_eq_right (by decide)]
    rw [handleChunk_idat caps st1 D2 H rfl]
    simp [ByteArray.size_append, size_chunk _ _ (show tyIHDRb.size = 4 from rfl), hD1s, st1, st2, H,
      show pngSig.size = 8 from rfl]
    try omega
  have s3 : chunkStep caps bs (45 + D2.size) st2 = .ok (.inl st2) := by
    rw [chunkStep_chunk caps bs (pngSig ++ chunk tyIHDRb D1 ++ chunk tyIDATb D2) tyIENDb ByteArray.empty
      ByteArray.empty st2 (45 + D2.size)
      (by rw [hbs', ByteArray.append_empty])
      (by simp [ByteArray.size_append, size_chunk _ _ (show tyIHDRb.size = 4 from rfl),
        size_chunk _ _ (show tyIDATb.size = 4 from rfl), hD1s, show pngSig.size = 8 from rfl]; try omega)
      rfl (by decide)]
    rw [show u32 tyIENDb 0 = tyIEND from rfl, ite_eq_left rfl]
  have hloop : chunkLoop caps bs bs.size 8 st0 = .ok st2 := by
    rw [show bs.size = (bs.size - 3) + 1 + 1 + 1 by omega, chunkLoop_next caps bs _ 8 st0 33 st1 s1,
      chunkLoop_next caps bs _ 33 st1 _ st2 s2, chunkLoop_end caps bs _ _ st2 st2 s3]
  -- decodeRaw
  unfold decodeWith decodeRaw
  rw [ite_eq_right (by intro hc; rcases hc with hc | hc; omega; rw [hsig] at hc; exact absurd hc (by decide))]
  rw [hloop]
  simp only [st2]
  rw [ite_eq_right (by simp [H]), ite_eq_right (by simp [hD0])]
  rw [rawSize_rgba8 w h hw1 hh1]
  rw [ite_eq_right (by omega)]
  rw [ByteArray.empty_append, hz]
  dsimp only [H]
  rw [ite_eq_right (by rw [hcat, e1]; omega), ite_eq_left rfl]
  have hrb : rowBytes ⟨w, h, 8, 6, 0⟩ w = w * 4 := by simp [rowBytes, channels]; try omega
  rw [hrb]
  rw [unfilterRows_rows px (w * 4) (bppOf _) h 0 ByteArray.empty ByteArray.empty _ (cat rows) true 0
    (by rw [← hrows, ByteArray.empty_append, ByteArray.append_empty]) rfl hbound]
  have hfin : ByteArray.emptyWithCapacity (h * (w * 4)) ++ px.extract (0 * (w * 4)) ((0 + h) * (w * 4)) = px := by
    rw [show ByteArray.emptyWithCapacity (h * (w * 4)) = ByteArray.empty from rfl, ByteArray.empty_append,
      Nat.zero_mul, e3, ← e4, ← hpx, ByteArray.extract_zero_size]
  rw [hfin]
  dsimp only
  rw [toRGBA_rgba8]
  dsimp only
  unfold finish
  rw [ite_eq_left hpx]

theorem size_cat_rows (w h : Nat) (px : ByteArray) (hpx : px.size = w * h * 4) :
    (cat (rowList px (w * 4) h 0)).size = h * (1 + w * 4) := by
  have hbound : (0 + h) * (w * 4) ≤ px.size := by
    rw [hpx, Nat.zero_add, Nat.mul_comm w h, Nat.mul_assoc]; exact Nat.le_refl _
  rw [size_cat_rowList px (w * 4) h 0 hbound, Nat.add_comm 1, Nat.mul_comm]

/-- The stored-block stream is a valid payload. -/
theorem stored_payload (X : ByteArray) (limit : Nat) (hl : X.size ≤ limit) (hX : X.size ≤ 2^29) :
    (zlibStored (storedPieces X)).size ≠ 0 ∧ (zlibStored (storedPieces X)).size < 2147483648 ∧
    zlibDecompress (zlibStored (storedPieces X)) limit = .ok X := by
  have hcatp := cat_storedPieces X
  have hlp := length_storedPieces X
  have hsz : (zlibStored (storedPieces X)).size = 2 + (5 * (storedPieces X).length + 5 + X.size) + 4 := by
    simp [zlibStored, ByteArray.size_append, size_be32, size_storedBlocks, hcatp]
  refine ⟨by omega, by omega, ?_⟩
  have := zlib_stored (storedPieces X) limit (storedPieces_small X) (by rw [hcatp]; exact hl)
  rwa [hcatp] at this

/-- **Round trip (stored encoder, VP-L3).** -/
theorem decodeWith_encodeStored (caps : Caps) (img : Image)
    (hw1 : 1 ≤ img.width) (hh1 : 1 ≤ img.height)
    (hw : img.width ≤ caps.maxDim) (hh : img.height ≤ caps.maxDim)
    (hwh : img.width * img.height ≤ caps.maxPixels)
    (hinf : img.height * (1 + img.width * 4) ≤ caps.maxInflated) (hcap : caps.maxInflated ≤ 2^29)
    (hpx : img.pixels.size = img.width * img.height * 4) :
    decodeWith caps (encodeStored img) = .ok img := by
  obtain ⟨w, h, px⟩ := img
  simp only at hw1 hh1 hw hh hwh hinf hpx ⊢
  have hs := size_cat_rows w h px hpx
  obtain ⟨h0, h31, hz⟩ := stored_payload (cat (rowList px (w * 4) h 0)) (h * (1 + w * 4)) (by omega) (by omega)
  exact decodeWith_payload caps w h px _ hw1 hh1 hw hh hwh hinf hcap hpx h0 h31 hz

/-- **Round trip (dynamic-Huffman encoder, VP-L3 F1).** For every RGBA8 image within the caps,
    decoding `encode img` returns `img`. When the encoder's runtime checks on its own Huffman
    tables fail it writes stored blocks instead; both branches are covered. -/
theorem decodeWith_encode (caps : Caps) (img : Image)
    (hw1 : 1 ≤ img.width) (hh1 : 1 ≤ img.height)
    (hw : img.width ≤ caps.maxDim) (hh : img.height ≤ caps.maxDim)
    (hwh : img.width * img.height ≤ caps.maxPixels)
    (hinf : img.height * (1 + img.width * 4) ≤ caps.maxInflated) (hcap : caps.maxInflated ≤ 2^29)
    (hpx : img.pixels.size = img.width * img.height * 4) :
    decodeWith caps (encode img) = .ok img := by
  obtain ⟨w, h, px⟩ := img
  simp only at hw1 hh1 hw hh hwh hinf hpx ⊢
  have hs := size_cat_rows w h px hpx
  unfold encode zlibAuto
  simp only
  generalize hX : cat (rowList px (w * 4) h 0) = X at hs
  cases hd : dynZlib X with
  | some D =>
    simp only
    have hz := dynZlib_spec X D (h * (1 + w * 4)) hd (by omega)
    obtain ⟨_, _, _, _, _, _, _, hD, hDs⟩ := dynZlib_some hd
    rw [← hX] at hz
    exact decodeWith_payload caps w h px D hw1 hh1 hw hh hwh hinf hcap hpx
      (by rw [hD]; simp [ByteArray.size_append]) (by omega) hz
  | none =>
    simp only
    obtain ⟨h0, h31, hz⟩ := stored_payload X (h * (1 + w * 4)) (by omega) (by omega)
    rw [← hX] at hz h0 h31 ⊢
    exact decodeWith_payload caps w h px _ hw1 hh1 hw hh hwh hinf hcap hpx h0 h31 hz

/-- The round trip with the default caps: every RGBA8 image with sides 1..32768,
    `w*h ≤ 2^26`, raw size `h*(1+4w) ≤ 2^29` and `w*h*4` pixel bytes. -/
theorem decode_encodeStored (img : Image)
    (hw1 : 1 ≤ img.width) (hh1 : 1 ≤ img.height) (hw : img.width ≤ 32768) (hh : img.height ≤ 32768)
    (hwh : img.width * img.height ≤ 2^26)
    (hinf : img.height * (1 + img.width * 4) ≤ 2^29)
    (hpx : img.pixels.size = img.width * img.height * 4) :
    decode (encodeStored img) = .ok img :=
  decodeWith_encodeStored Caps.default img hw1 hh1 hw hh hwh hinf (by decide) hpx

/-- **VP-L3 F1 theorem**: the dynamic-Huffman encoder round-trips with the default caps, for every
    RGBA8 image with sides 1..32768, `w*h ≤ 2^26`, raw size `h*(1+4w) ≤ 2^29` and `w*h*4` pixel bytes. -/
theorem decode_encode (img : Image)
    (hw1 : 1 ≤ img.width) (hh1 : 1 ≤ img.height) (hw : img.width ≤ 32768) (hh : img.height ≤ 32768)
    (hwh : img.width * img.height ≤ 2^26)
    (hinf : img.height * (1 + img.width * 4) ≤ 2^29)
    (hpx : img.pixels.size = img.width * img.height * 4) :
    decode (encode img) = .ok img :=
  decodeWith_encode Caps.default img hw1 hh1 hw hh hwh hinf (by decide) hpx

/-- **Bar 2 size theorem.** Whatever the input bytes and caps, an `ok` result has exactly
    `width * height * 4` RGBA bytes. -/
theorem decodeWith_size (caps : Caps) (bs : ByteArray) (img : Image)
    (h : decodeWith caps bs = .ok img) : img.pixels.size = img.width * img.height * 4 := by
  unfold decodeWith at h
  split at h
  · exact absurd h (by intro hc; cases hc)
  · rename_i r _
    unfold finish at h
    split at h
    · rename_i hs; cases h; exact hs
    · exact absurd h (by intro hc; cases hc)

theorem decode_size (bs : ByteArray) (img : Image) (h : decode bs = .ok img) :
    img.pixels.size = img.width * img.height * 4 := decodeWith_size Caps.default bs img h

end Png
