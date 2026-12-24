import Png.Encode

/-! Byte-level lemmas used by the round-trip proof. -/
namespace Png

theorem byteAt_of_lt {bs : ByteArray} {i : Nat} (h : i < bs.size) : byteAt bs i = bs[i] := by
  simp [byteAt, getElem?_pos bs i h]

theorem byteAt_of_ge {bs : ByteArray} {i : Nat} (h : bs.size ≤ i) : byteAt bs i = 0 := by
  simp [byteAt, getElem?_neg bs i (by omega)]

theorem byteAt_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  have h' : i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [byteAt_of_lt h', byteAt_of_lt h, ByteArray.getElem_append_left h]

theorem byteAt_append_right (a b : ByteArray) (k : Nat) :
    byteAt (a ++ b) (a.size + k) = byteAt b k := by
  by_cases h : k < b.size
  · have h' : a.size + k < (a ++ b).size := by simp [ByteArray.size_append]; omega
    rw [byteAt_of_lt h', byteAt_of_lt h, ByteArray.getElem_append_right (by omega)]
    simp
  · rw [byteAt_of_ge (by simp [ByteArray.size_append]; omega), byteAt_of_ge (by omega)]

theorem byteAt_append_right' (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    byteAt (a ++ b) i = byteAt b (i - a.size) := by
  have := byteAt_append_right a b (i - a.size)
  rwa [show a.size + (i - a.size) = i by omega] at this

theorem u32_append_right (a b : ByteArray) (k : Nat) : u32 (a ++ b) (a.size + k) = u32 b k := by
  simp only [u32]
  rw [show a.size + k + 1 = a.size + (k+1) by omega, show a.size + k + 2 = a.size + (k+2) by omega,
    show a.size + k + 3 = a.size + (k+3) by omega]
  simp only [byteAt_append_right]

theorem u32_append_left (a b : ByteArray) (k : Nat) (h : k + 4 ≤ a.size) : u32 (a ++ b) k = u32 a k := by
  simp only [u32]
  rw [byteAt_append_left (by omega), byteAt_append_left (by omega), byteAt_append_left (by omega),
    byteAt_append_left (by omega)]

theorem size_be32 (v : Nat) : (be32 v).size = 4 := rfl

theorem u32_lit (x0 x1 x2 x3 : UInt8) :
    u32 ⟨#[x0, x1, x2, x3]⟩ 0 = x0.toNat * 16777216 + x1.toNat * 65536 + x2.toNat * 256 + x3.toNat := rfl

theorem u32_be32 (v : Nat) (h : v < 2^32) : u32 (be32 v) 0 = v := by
  simp only [be32, u32_lit]
  simp
  omega

theorem crcGo_append_right (a b : ByteArray) (c : UInt32) (i n : Nat) :
    crcGo (a ++ b) c (a.size + i) n = crcGo b c i n := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    simp only [crcGo, byteAt_append_right]
    rw [show a.size + i + 1 = a.size + (i+1) by omega, ih]

theorem crcGo_append_left (a b : ByteArray) (c : UInt32) (i n : Nat) (h : i + n ≤ a.size) :
    crcGo (a ++ b) c i n = crcGo a c i n := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    simp only [crcGo, byteAt_append_left (show i < a.size by omega)]
    rw [ih _ _ (by omega)]

theorem u32_head (a b : ByteArray) (ha : a.size = 4) : u32 (a ++ b) 0 = u32 a 0 :=
  u32_append_left a b 0 (by omega)

theorem u32_at (A W B : ByteArray) (hW : 4 ≤ W.size) : u32 (A ++ (W ++ B)) A.size = u32 W 0 := by
  have := u32_append_right A (W ++ B) 0
  simp only [Nat.add_zero] at this
  rw [this, u32_append_left W B 0 (by omega)]

theorem size_extract_empty {a : ByteArray} {i j : Nat} (h : a.size ≤ i) : a.extract i j = ByteArray.empty := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract]; omega
  · intro k hk; simp [ByteArray.size_extract] at hk; omega

theorem extract_window (A W B : ByteArray) : (A ++ (W ++ B)).extract A.size (A.size + W.size) = W := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract, ByteArray.size_append]; try omega
  · intro i hi hi'
    rw [ByteArray.getElem_extract]
    have e1 := byteAt_append_right A (W ++ B) i
    have e2 : byteAt (W ++ B) i = byteAt W i := byteAt_append_left hi'
    have hs : A.size + i < (A ++ (W ++ B)).size := by simp [ByteArray.size_append]; omega
    rw [byteAt_of_lt hs, e2, byteAt_of_lt hi'] at e1
    exact e1

theorem crcGo_window (A W B : ByteArray) (c : UInt32) :
    crcGo (A ++ (W ++ B)) c A.size W.size = crcGo W c 0 W.size := by
  have := crcGo_append_right A (W ++ B) c 0 W.size
  simp only [Nat.add_zero] at this
  rw [this, crcGo_append_left W B c 0 W.size (by omega)]

theorem size_chunk (ty d : ByteArray) (hty : ty.size = 4) : (chunk ty d).size = 12 + d.size := by
  simp [chunk, ByteArray.size_append, size_be32, hty]; omega

theorem u32_at' (A W B : ByteArray) (k : Nat) (hk : k = A.size) (hW : 4 ≤ W.size) :
    u32 (A ++ (W ++ B)) k = u32 W 0 := by subst hk; exact u32_at A W B hW

theorem extract_window' (A W B : ByteArray) (i j : Nat) (hi : i = A.size) (hj : j = A.size + W.size) :
    (A ++ (W ++ B)).extract i j = W := by subst hi hj; exact extract_window A W B

theorem crcGo_window' (A W B : ByteArray) (c : UInt32) (i n : Nat) (hi : i = A.size) (hn : n = W.size) :
    crcGo (A ++ (W ++ B)) c i n = crcGo W c 0 W.size := by subst hi hn; exact crcGo_window A W B c

theorem chunkStep_chunk (caps : Caps) (bs pre ty d post : ByteArray) (st : PState) (p : Nat)
    (hbs : bs = (pre ++ chunk ty d) ++ post) (hp : p = pre.size)
    (hty : ty.size = 4) (hd : d.size < 2147483648) :
    chunkStep caps bs p st =
      if u32 ty 0 = tyIEND then .ok (.inl st) else
      match handleChunk caps st (u32 ty 0) d with
      | .error e => .error e
      | .ok st' => .ok (.inr (pre.size + 12 + d.size, st')) := by
  subst hp
  generalize hc : (crc32 (ty ++ d) 0 (ty ++ d).size) = c
  have hsize : bs.size = pre.size + 12 + d.size + post.size := by
    rw [hbs]; simp [ByteArray.size_append, size_chunk ty d hty]; omega
  have hR : bs = pre ++ (be32 d.size ++ (ty ++ (d ++ (be32 c.toNat ++ post)))) := by
    rw [hbs, ← hc]; simp [chunk, ByteArray.append_assoc]
  have hlen : u32 bs pre.size = d.size := by
    rw [hR, u32_at pre _ _ (by simp [size_be32]), u32_be32 _ (by omega)]
  have hty' : u32 bs (pre.size + 4) = u32 ty 0 := by
    have : bs = (pre ++ be32 d.size) ++ (ty ++ (d ++ (be32 c.toNat ++ post))) := by
      rw [hR]; simp [ByteArray.append_assoc]
    rw [this]
    exact u32_at' _ _ _ _ (by simp [ByteArray.size_append, size_be32]) (by omega)
  have hcrcv : u32 bs (pre.size + 8 + d.size) = c.toNat := by
    have : bs = (pre ++ be32 d.size ++ (ty ++ d)) ++ (be32 c.toNat ++ post) := by
      rw [hR]; simp [ByteArray.append_assoc]
    rw [this]
    have h2 := u32_append_right (pre ++ be32 d.size ++ (ty ++ d)) (be32 c.toNat ++ post) 0
    rw [Nat.add_zero] at h2
    have hpos : (pre ++ be32 d.size ++ (ty ++ d)).size = pre.size + 8 + d.size := by
      simp [ByteArray.size_append, size_be32, hty]; omega
    rw [hpos] at h2
    rw [h2, u32_head _ _ (size_be32 _), u32_be32 _ (UInt32.toNat_lt _)]
  have hcrc : crc32 bs (pre.size + 4) (d.size + 4) = c := by
    have : bs = (pre ++ be32 d.size) ++ ((ty ++ d) ++ (be32 c.toNat ++ post)) := by
      rw [hR]; simp [ByteArray.append_assoc]
    simp only [crc32]
    rw [this, crcGo_window' _ _ _ _ _ _ (by simp [ByteArray.size_append, size_be32])
      (by simp [ByteArray.size_append, hty]; omega), ← hc]
    rfl
  have hdat : bs.extract (pre.size + 8) (pre.size + 8 + d.size) = d := by
    have : bs = (pre ++ be32 d.size ++ ty) ++ (d ++ (be32 c.toNat ++ post)) := by
      rw [hR]; simp [ByteArray.append_assoc]
    rw [this]
    exact extract_window' _ _ _ _ _ (by simp [ByteArray.size_append, size_be32, hty]; try omega)
      (by simp [ByteArray.size_append, size_be32, hty]; try omega)
  unfold chunkStep
  simp only [hlen, hsize]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hcrc, hcrcv, ite_eq_right (by simp), hty', hdat]
  rfl

/-! ## Adler-32 stays below 2^32 -/

theorem adlerGo_lt (bs : ByteArray) (a b : UInt32) (i n : Nat) (ha : a.toNat < 65521) (hb : b.toNat < 65521) :
    (adlerGo bs a b i n).1.toNat < 65521 ∧ (adlerGo bs a b i n).2.toNat < 65521 := by
  induction n generalizing a b i with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    simp only [adlerGo]
    apply ih <;> rw [UInt32.toNat_mod] <;> exact Nat.mod_lt _ (by decide)

theorem adler32_lt (bs : ByteArray) : adler32 bs < 2^32 := by
  have h := adlerGo_lt bs 1 0 0 bs.size (by decide) (by decide)
  unfold adler32
  revert h
  generalize adlerGo bs 1 0 0 bs.size = r
  rcases r with ⟨a, b⟩
  intro ⟨h1, h2⟩
  simp only at h1 h2 ⊢
  omega

/-! ## DEFLATE stored blocks -/

/-- A block whose first byte is 0 (BFINAL 0, BTYPE 00) at an aligned position. -/
theorem blocks_step0 (src : ByteArray) (limit f p : Nat) (out : ByteArray)
    (hp : p < src.size) (hb : byteAt src p = 0) :
    blocks src limit (f+1) ⟨p, 0, 0⟩ out =
      match stored src limit ⟨p+1, 0, 5⟩ out with
      | .error e => .error e
      | .ok (out, s) => blocks src limit f s out := by
  simp [blocks, getBits, fillGo, hp, hb]
  rfl

/-- A block whose first byte is 1 (BFINAL 1, BTYPE 00) at an aligned position. -/
theorem blocks_step1 (src : ByteArray) (limit f p : Nat) (out : ByteArray)
    (hp : p < src.size) (hb : byteAt src p = 1) :
    blocks src limit (f+1) ⟨p, 0, 0⟩ out = stored src limit ⟨p+1, 0, 5⟩ out := by
  simp [blocks, getBits, fillGo, hp, hb]
  split <;> simp_all

theorem size_blockHdr (fin : UInt8) (n : Nat) : (blockHdr fin n).size = 5 := rfl

theorem byteAt_at (A X : ByteArray) (k : Nat) (hk : k = A.size) : byteAt (A ++ X) k = byteAt X 0 := by
  subst hk; have := byteAt_append_right A X 0; simpa using this

theorem byteAt_at' (A X : ByteArray) (k j : Nat) (hk : k = A.size + j) : byteAt (A ++ X) k = byteAt X j := by
  subst hk; exact byteAt_append_right A X j

theorem stored_hdr (A b T out : ByteArray) (fin : UInt8) (limit : Nat) (bf : UInt32)
    (hb : b.size < 65536) (hl : out.size + b.size ≤ limit) :
    stored (A ++ (blockHdr fin b.size ++ (b ++ T))) limit ⟨A.size + 1, bf, 5⟩ out =
      .ok (out ++ b, ⟨A.size + 5 + b.size, 0, 0⟩) := by
  generalize hs : A ++ (blockHdr fin b.size ++ (b ++ T)) = src
  have hsz : src.size = A.size + 5 + b.size + T.size := by
    rw [← hs]; simp [ByteArray.size_append, size_blockHdr]; omega
  have hk : ∀ j, j < 5 → ∀ k, k = A.size + j → byteAt src k = byteAt (blockHdr fin b.size) j := by
    intro j hj k hk
    rw [← hs, byteAt_at' A _ k j hk, byteAt_append_left (by rw [size_blockHdr]; omega)]
  have e1 := hk 1 (by omega) (A.size + 1 - 5 / 8) (by omega)
  have e2 := hk 2 (by omega) (A.size + 1 - 5 / 8 + 1) (by omega)
  have e3 := hk 3 (by omega) (A.size + 1 - 5 / 8 + 2) (by omega)
  have e4 := hk 4 (by omega) (A.size + 1 - 5 / 8 + 3) (by omega)
  have hlen : (byteAt (blockHdr fin b.size) 1).toNat + (byteAt (blockHdr fin b.size) 2).toNat * 256 = b.size := by
    show ((b.size % 256).toUInt8).toNat + ((b.size / 256 % 256).toUInt8).toNat * 256 = b.size
    simp; omega
  have hnlen : (byteAt (blockHdr fin b.size) 3).toNat + (byteAt (blockHdr fin b.size) 4).toNat * 256 = 65535 - b.size := by
    show (((65535 - b.size) % 256).toUInt8).toNat + (((65535 - b.size) / 256 % 256).toUInt8).toNat * 256 = 65535 - b.size
    simp; omega
  have hx : src.extract (A.size + 1 - 5 / 8 + 4) (A.size + 1 - 5 / 8 + 4 + b.size) = b := by
    rw [← hs, ← ByteArray.append_assoc]
    exact extract_window' _ _ _ _ _ (by simp [ByteArray.size_append, size_blockHdr]; try omega)
      (by simp [ByteArray.size_append, size_blockHdr]; try omega)
  simp only [stored]
  rw [e1, e2, e3, e4, hlen, hnlen, hx]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2 <;> try omega

theorem size_storedBlocks (rows : List ByteArray) :
    (storedBlocks rows).size = 5 * rows.length + 5 + (cat rows).size := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    simp [storedBlocks, storedBlock, cat, ByteArray.size_append, size_blockHdr, ih]; omega

theorem blocks_storedBlocks (limit : Nat) (rows : List ByteArray) :
    ∀ (A T out src : ByteArray) (f p : Nat), src = A ++ (storedBlocks rows ++ T) → p = A.size →
    (∀ r ∈ rows, r.size < 65536) → out.size + (cat rows).size ≤ limit → rows.length < f →
    blocks src limit f ⟨p, 0, 0⟩ out = .ok (out ++ cat rows, ⟨A.size + (storedBlocks rows).size, 0, 0⟩) := by
  induction rows with
  | nil =>
    intro A T out src f p hsrc hp _ hl hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hsrc' : src = A ++ (blockHdr 1 ByteArray.empty.size ++ (ByteArray.empty ++ T)) := by
      rw [hsrc]; rfl
    rw [blocks_step1 src limit g p out (by rw [hsrc]; simp [ByteArray.size_append, storedBlocks, finalEmpty, size_blockHdr]; omega)
      (by rw [hsrc', byteAt_at A _ p hp]; rfl)]
    rw [hsrc', hp, stored_hdr A ByteArray.empty T out 1 limit 0 (by decide) (by simpa [cat] using hl)]
    simp [cat, storedBlocks, finalEmpty, size_blockHdr]
  | cons b bs ih =>
    intro A T out src f p hsrc hp hrows hl hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hb : b.size < 65536 := hrows b (by simp)
    have hsrc' : src = A ++ (blockHdr 0 b.size ++ (b ++ (storedBlocks bs ++ T))) := by
      rw [hsrc]; simp [storedBlocks, storedBlock, ByteArray.append_assoc]
    rw [blocks_step0 src limit g p out (by rw [hsrc']; simp [ByteArray.size_append, size_blockHdr]; omega)
      (by rw [hsrc', byteAt_at A _ p hp]; rfl)]
    have hcat : (cat (b :: bs)).size = b.size + (cat bs).size := by simp [cat, ByteArray.size_append]
    rw [hsrc', hp, stored_hdr A b _ out 0 limit 0 hb (by omega)]
    simp only []
    rw [← hsrc']
    rw [ih (A ++ storedBlock b) T (out ++ b) src g (A.size + 5 + b.size)
      (by rw [hsrc]; simp [storedBlocks, ByteArray.append_assoc])
      (by simp [storedBlock, ByteArray.size_append, size_blockHdr]; omega)
      (fun r hr => hrows r (by simp [hr]))
      (by simp [ByteArray.size_append]; omega) (by simp at hf; omega)]
    simp [cat, storedBlocks, storedBlock, ByteArray.append_assoc, ByteArray.size_append, size_blockHdr]
    omega

/-! ## zlib wrapper -/

@[simp] theorem size_mk1 (a : UInt8) : (ByteArray.mk #[a]).size = 1 := rfl
@[simp] theorem size_mk2 (a b : UInt8) : (ByteArray.mk #[a, b]).size = 2 := rfl

theorem zlib_stored (rows : List ByteArray) (limit : Nat)
    (hrows : ∀ r ∈ rows, r.size < 65536) (hl : (cat rows).size ≤ limit) :
    zlibDecompress (zlibStored rows) limit = .ok (cat rows) := by
  generalize hz : zlibStored rows = src
  have hsb := size_storedBlocks rows
  have hsz : src.size = 2 + (storedBlocks rows).size + 4 := by
    rw [← hz]; simp [zlibStored, ByteArray.size_append, size_be32]
  have h0 : byteAt src 0 = 0x78 := by
    rw [← hz, zlibStored, byteAt_append_left (by simp [ByteArray.size_append]; omega),
      byteAt_append_left (by decide)]; rfl
  have h1 : byteAt src 1 = 0x01 := by
    rw [← hz, zlibStored, byteAt_append_left (by simp [ByteArray.size_append]; omega),
      byteAt_append_left (by decide)]; rfl
  have hbl : blocks src limit (8 * src.size + 8) ⟨2, 0, 0⟩ ByteArray.empty =
      .ok (ByteArray.empty ++ cat rows, ⟨(ByteArray.mk #[0x78, 0x01]).size + (storedBlocks rows).size, 0, 0⟩) :=
    blocks_storedBlocks limit rows (ByteArray.mk #[0x78, 0x01]) (be32 (adler32 (cat rows))) ByteArray.empty src
      (8 * src.size + 8) 2 (by rw [← hz, zlibStored, ByteArray.append_assoc]) rfl hrows
      (by simpa using hl) (by omega)
  have hu : u32 src (2 + (storedBlocks rows).size) = adler32 (cat rows) := by
    rw [← hz, zlibStored]
    have := u32_append_right (ByteArray.mk #[0x78, 0x01] ++ storedBlocks rows) (be32 (adler32 (cat rows))) 0
    rw [Nat.add_zero, show (ByteArray.mk #[0x78, 0x01] ++ storedBlocks rows).size = 2 + (storedBlocks rows).size by
      simp [ByteArray.size_append]] at this
    rw [this, u32_be32 _ (adler32_lt _)]
  unfold zlibDecompress
  rw [ite_eq_right (by omega)]
  simp only [h0, h1]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  unfold inflateRaw
  rw [hbl]
  simp only [ByteArray.empty_append]
  rw [size_mk2, Nat.zero_div, Nat.sub_zero]
  rw [ite_eq_right (by omega), hu]
  simp

/-! ## Scanlines: every row filter 0 -/

theorem size_row (px : ByteArray) (rb y : Nat) (h : y * rb + rb ≤ px.size) :
    (ByteArray.mk #[0] ++ px.extract (y * rb) (y * rb + rb)).size = rb + 1 := by
  simp [ByteArray.size_append]; omega

theorem rowList_sizes (px : ByteArray) (rb : Nat) : ∀ (k y : Nat), (y + k) * rb ≤ px.size →
    ∀ r ∈ rowList px rb k y, r.size = rb + 1 := by
  intro k
  induction k with
  | zero => intro y _ r hr; simp [rowList] at hr
  | succ k ih =>
    intro y hk r hr
    simp only [rowList, List.mem_cons] at hr
    rcases hr with rfl | hr
    · apply size_row; simp only [Nat.add_mul, Nat.one_mul] at hk; omega
    · exact ih (y+1) (by rw [show y + 1 + k = y + (k + 1) by omega]; exact hk) r hr

theorem unfilterRows_rows (px : ByteArray) (rb bpp : Nat) : ∀ (k y : Nat) (A T out raw : ByteArray)
    (first : Bool) (p : Nat), raw = A ++ (cat (rowList px rb k y) ++ T) → p = A.size →
    (y + k) * rb ≤ px.size →
    unfilterRows raw rb bpp k p first out = .ok (out ++ px.extract (y * rb) ((y + k) * rb)) := by
  intro k
  induction k with
  | zero =>
    intro y A T out raw first p _ _ _
    simp [unfilterRows, ByteArray.extract_same, ByteArray.append_empty]
  | succ k ih =>
    intro y A T out raw first p hraw hp hk
    have hk' : y * rb + rb + k * rb ≤ px.size := by
      simp only [Nat.add_mul, Nat.one_mul] at hk; omega
    generalize hE : px.extract (y * rb) (y * rb + rb) = E
    have hEs : E.size = rb := by rw [← hE]; simp; try omega
    have hraw' : raw = (A ++ ByteArray.mk #[0]) ++ (E ++ (cat (rowList px rb k (y+1)) ++ T)) := by
      rw [hraw, ← hE]; simp [rowList, cat, ByteArray.append_assoc]
    have hsz : A.size + 1 + rb ≤ raw.size := by
      rw [hraw']; simp [ByteArray.size_append, hEs]; try omega
    have hb : byteAt raw p = 0 := by
      rw [hraw', byteAt_append_left (by simp [ByteArray.size_append]; omega),
        byteAt_at A _ p hp]; rfl
    have hx : raw.extract (p + 1) (p + 1 + rb) = E :=
      hraw' ▸ extract_window' _ _ _ _ _ (by simp [ByteArray.size_append, hp]) (by simp [ByteArray.size_append, hp, hEs])
    simp only [unfilterRows]
    rw [ite_eq_right (by omega)]
    simp only [hb, UInt8.toNat_zero, ite_true, hx]
    rw [ih (y+1) (A ++ (ByteArray.mk #[0] ++ E)) T (out ++ E) raw false (p + 1 + rb)
      (by rw [hraw']; simp [ByteArray.append_assoc])
      (by simp [ByteArray.size_append, hp, hEs]; omega)
      (by simp only [Nat.add_mul, Nat.one_mul]; omega)]
    have hfin : px.extract (y * rb) (y * rb + rb) ++ px.extract (y * rb + rb) ((y + 1 + k) * rb) =
        px.extract (y * rb) ((y + (k + 1)) * rb) := by
      rw [ByteArray.extract_append_extract]
      congr 1 <;> (try simp only [Nat.add_mul, Nat.one_mul]) <;> omega
    rw [ByteArray.append_assoc, ← hE, show (y + 1) * rb = y * rb + rb by simp [Nat.add_mul], hfin]

theorem size_cat_rowList (px : ByteArray) (rb : Nat) : ∀ (k y : Nat), (y + k) * rb ≤ px.size →
    (cat (rowList px rb k y)).size = k * (rb + 1) := by
  intro k
  induction k with
  | zero => intro y _; simp [rowList, cat]
  | succ k ih =>
    intro y hk
    have hk' : y * rb + rb + k * rb ≤ px.size := by
      simp only [Nat.add_mul, Nat.one_mul] at hk; omega
    simp only [rowList, cat, ByteArray.size_append, size_mk1, ByteArray.size_extract]
    rw [ih (y+1) (by simp only [Nat.add_mul, Nat.one_mul]; omega)]
    simp only [Nat.add_mul, Nat.one_mul]; omega

end Png
