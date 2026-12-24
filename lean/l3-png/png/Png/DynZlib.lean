import Png.DynProof
/-! # The dynamic zlib stream decodes to its input (VP-L3 F1 proof, part 4)

  `dynZlib_spec`: whenever the encoder emits a dynamic-Huffman zlib stream `D` for `X`
  (`dynZlib X = some D`), the decoder's `zlibDecompress D limit` returns exactly `X` for every
  `limit ≥ X.size`. The writer side (`writeFields`, `finish`) is linked to the reader side
  (`Rd`) bit by bit. -/

namespace Png

/-! ## One whole dynamic block -/

theorem blocks_dyn (src : ByteArray) (limit : Nat) (c : Codes) (vals lens : List Nat) (cl : Array Nat)
    (clt lt dt : HTable) (toks : List Tok) (E f : Nat) (s : BitState) (q : Nat)
    (hvl : vals.length = 19) (hcl : clSet (Array.replicate 19 0) 0 vals = cl)
    (hclt : buildTable cl false = .ok clt) (hlen : lens.length = 316)
    (hlv : ∀ v ∈ lens, v < 16 ∧ symOK clt cl (canon cl) v = true)
    (h256 : lens.toArray.getD 256 0 ≠ 0)
    (hlt : buildTable (lens.toArray.extract 0 286) true = .ok lt)
    (hdt : buildTable (lens.toArray.extract 286 316) true = .ok dt)
    (hlt' : tableOK lt c.L1 c.R1 286 = true) (hdt' : tableOK dt c.L2 c.R2 30 = true)
    (heob : c.L1.getD 256 0 ≠ 0)
    (htok : toksOK c.L1 c.L2 0 toks = true) (hlim : (toks.foldl expandTok ByteArray.empty).size ≤ limit)
    (h : Inv src s q)
    (hR : Rd src E q ((1, 1) :: (2, 2) :: (29, 5) :: (29, 5) :: (15, 4) ::
      (clFields vals ++ (lenFields cl (canon cl) lens ++ (toks.flatMap (tokFields c) ++ (eobFields c ++ [])))))) :
    ∃ s', blocks src limit (f+1) s ByteArray.empty = .ok (toks.foldl expandTok ByteArray.empty, s') ∧
      Inv src s' E := by
  obtain ⟨s1, e1, h1, hR1⟩ := getBits_field h hR
  obtain ⟨s2, e2, h2, hR2⟩ := getBits_field h1 hR1
  obtain ⟨s3, q3, e3, h3, hR3⟩ :=
    readDynamic_spec src E _ vals lens cl clt lt dt hvl hcl hclt hlen hlv h256 hlt hdt s2 _ h2 hR2
  have hsz := size_foldl_expand toks ByteArray.empty
  have hlen' := toksOK_len 0 toks htok
  obtain ⟨s4, q4, e4, h4, hR4⟩ := codes_spec src limit lt dt c E [] hlt' hdt' heob toks
    (limit - ByteArray.empty.size + 1) s3 q3 ByteArray.empty (by simpa using htok) hlim
    (by simp at hsz ⊢; omega) h3 hR3
  have hq : q4 = E := by have := hR4.2.2.1; simpa [slen] using this
  subst hq
  refine ⟨s4, ?_, h4⟩
  simp only [blocks, e1, e2, e3, e4, show ¬ ((2 : Nat) = 0) by decide, show ¬ ((2 : Nat) = 1) by decide,
    ↓reduceIte]

/-! ## The writer emits the fields the reader expects -/

theorem writeFields_append : ∀ (A B : List (Nat × Nat)) (w : BW),
    writeFields (A ++ B) w = writeFields B (writeFields A w)
  | [], B, w => rfl
  | (v, k) :: A, B, w => by simp only [List.cons_append, writeFields]; exact writeFields_append A B _

theorem foldl_writeFields (c : Codes) : ∀ (ts : List Tok) (w : BW),
    ts.foldl (fun w t => writeFields (tokFields c t) w) w = writeFields (ts.flatMap (tokFields c)) w
  | [], w => rfl
  | t :: ts, w => by rw [List.foldl_cons, foldl_writeFields c ts, List.flatMap_cons, writeFields_append]

theorem FieldsOK_append {A B : List (Nat × Nat)} (ha : FieldsOK A) (hb : FieldsOK B) : FieldsOK (A ++ B) := by
  intro f hf
  rcases List.mem_append.1 hf with h | h
  · exact ha f h
  · exact hb f h

theorem symOK_field {t : HTable} {lens rc : Array Nat} {s : Nat} (h : symOK t lens rc s = true) :
    FieldsOK [(rc.getD s 0, lens.getD s 0)] := by
  obtain ⟨_, h2, h3, h4, _⟩ := symOK_spec h
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  exact ⟨h4, by omega⟩

theorem lenExtra_le : ∀ i, i < 29 → lenExtra.getD i 0 ≤ 16 := by decide
theorem distExtra_le : ∀ i, i < 30 → distExtra.getD i 0 ≤ 16 := by decide

theorem toks_FieldsOK {lt dt : HTable} (c : Codes) (hlt : tableOK lt c.L1 c.R1 286 = true)
    (hdt : tableOK dt c.L2 c.R2 30 = true) :
    ∀ (n : Nat) (ts : List Tok), toksOK c.L1 c.L2 n ts = true → FieldsOK (ts.flatMap (tokFields c))
  | _, [], _ => by intro f hf; simp at hf
  | n, .lit b :: ts, h => by
    simp only [toksOK, tokOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.flatMap_cons]
    refine FieldsOK_append ?_ (toks_FieldsOK c hlt hdt _ ts h.2)
    exact symOK_field (tableOK_spec hlt (by have := b.toNat_lt; omega) h.1)
  | n, .ref len dist :: ts, h => by
    simp only [toksOK, tokOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlb⟩, hle⟩, hd⟩, hdb⟩, hde⟩, hdn⟩, hL1⟩, hL2⟩, h'⟩ := h
    rw [List.flatMap_cons]
    refine FieldsOK_append ?_ (toks_FieldsOK c hlt hdt _ ts h')
    simp only [tokFields]
    generalize findSym lenBase 29 len = i at *
    generalize findSym distBase 30 dist = d at *
    have hs1 : symOK lt c.L1 c.R1 (257 + i) = true := tableOK_spec hlt (by omega) hL1
    have hs3 : symOK dt c.L2 c.R2 d = true := tableOK_spec hdt hd hL2
    have f1 := symOK_field hs1
    have f3 := symOK_field hs3
    have := lenExtra_le i hi
    have := distExtra_le d hd
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact f1 _ (by simp)
    · exact ⟨hle, by omega⟩
    · exact f3 _ (by simp)
    · exact ⟨hde, by omega⟩

/-! ## What `dynZlib` returning `some D` tells us -/

theorem dynZlib_some {X D : ByteArray} (h : dynZlib X = some D) : ∃ clt lt dt,
    buildTable (mkPlan X).cl false = .ok clt ∧
    buildTable ((mkPlan X).lens.extract 0 286) true = .ok lt ∧
    buildTable ((mkPlan X).lens.extract 286 316) true = .ok dt ∧
    dynCheck X (mkPlan X) clt lt dt = true ∧
    D = ByteArray.mk #[0x78, 0x01] ++ dynBody (mkPlan X) ++ be32 (adler32 X) ∧ D.size < 1073741824 := by
  unfold dynZlib at h
  simp only at h
  split at h
  next clt lt dt e1 e2 e3 =>
    split at h
    next hc =>
      split at h
      next hs =>
        have hD := (Option.some.inj h).symm
        exact ⟨clt, lt, dt, e1, e2, e3, hc, hD, hD ▸ hs⟩
      next => cases h
    next => cases h
  next => cases h

/-! ## The theorem -/

/-- **Dynamic-Huffman round trip at the zlib level.** If the encoder emits the dynamic stream `D`
    for `X`, the decoder returns `X` (for any output limit at least `X.size`). -/
theorem dynZlib_spec (X D : ByteArray) (limit : Nat) (h : dynZlib X = some D) (hl : X.size ≤ limit) :
    zlibDecompress D limit = .ok X := by
  obtain ⟨clt, lt, dt, hclt, hlt, hdt, hc, hD, -⟩ := dynZlib_some h
  have hcl : (mkPlan X).cl = clSet (Array.replicate 19 0) 0 (mkPlan X).vals.toList := rfl
  generalize mkPlan X = p at hclt hlt hdt hc hD hcl
  simp only [dynCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hls, hvs⟩, hv8⟩, hlv⟩, h256⟩, hclok⟩, hltok⟩, hdtok⟩, htoks⟩, hX⟩ := hc
  have hX' : p.toks.toList.foldl expandTok ByteArray.empty = X := by
    rw [Array.foldl_toList]; simpa using hX
  -- the fields
  obtain ⟨c, hc⟩ : ∃ c : Codes, c = ⟨p.lens.extract 0 286, canon (p.lens.extract 0 286), p.lens.extract 286 316,
    canon (p.lens.extract 286 316)⟩ := ⟨_, rfl⟩
  have hc1 : p.lens.extract 0 286 = c.L1 := by rw [hc]
  have hc2 : canon (p.lens.extract 0 286) = c.R1 := by rw [hc]
  have hc3 : p.lens.extract 286 316 = c.L2 := by rw [hc]
  have hc4 : canon (p.lens.extract 286 316) = c.R2 := by rw [hc]
  have h256' := h256
  rw [hc2, hc1] at hltok
  rw [hc4, hc3] at hdtok
  rw [hc1, hc3] at htoks
  rw [hc1] at h256'
  let allF : List (Nat × Nat) := hdrFields ++ (clFields p.vals.toList ++
    (lenFields p.cl (canon p.cl) p.lens.toList ++ (p.toks.toList.flatMap (tokFields c) ++ (eobFields c ++ []))))
  have hsym : ∀ v ∈ p.lens.toList, v < 16 ∧ symOK clt p.cl (canon p.cl) v = true := by
    intro v hv
    have := hlv v hv
    exact ⟨this.1, tableOK_spec hclok (by omega) this.2⟩
  have hF : FieldsOK allF := by
    refine FieldsOK_append (by unfold FieldsOK hdrFields; decide) (FieldsOK_append ?_ (FieldsOK_append ?_
      (FieldsOK_append (toks_FieldsOK c hltok hdtok 0 _ htoks) (FieldsOK_append
        (symOK_field (tableOK_spec hltok (by decide) h256')) (by intro f hf; simp at hf)))))
    · intro f hf
      simp only [clFields, List.mem_map] at hf
      obtain ⟨v, hv, rfl⟩ := hf
      exact ⟨by have := hv8 v hv; simp only; omega, by simp only; omega⟩
    · intro f hf
      simp only [lenFields, List.mem_map] at hf
      obtain ⟨v, hv, rfl⟩ := hf
      exact symOK_field (hsym v hv).2 _ (by simp)
  have hbody : dynBody p = (writeFields allF bwEmpty).finish := by
    simp only [allF, dynBody, ← Array.foldl_toList, foldl_writeFields, writeFields_append, List.append_nil, hc]
  -- writer invariant
  obtain ⟨hW, hWn⟩ := writeFields_spec allF bwEmpty 0 0 bwEmpty_WR (by decide) hF
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at hW
  obtain ⟨hfs, hbits⟩ := finish_spec _ _ _ hW hWn
  rw [← hbody] at hfs hbits
  generalize hL : slen allF = L at hfs hbits
  have hDs : D.size = 2 + (L + 7) / 8 + 4 := by
    rw [hD]; simp [ByteArray.size_append, size_be32, hfs]
  -- the reader sees the fields from bit 16
  have hRd : Rd D (16 + L) 16 allF := by
    refine ⟨?_, hF, by rw [hL], by omega⟩
    rw [hL, bitsVal_of_bits D 16 (sval allF) L, Nat.mod_eq_of_lt (hL ▸ sval_lt allF hF)]
    intro k hk
    rw [← hbits k hk]
    unfold bitOf
    rw [show (16 + k) / 8 = 2 + k / 8 by omega, show (16 + k) % 8 = k % 8 by omega, hD,
      byteAt_append_left (by simp [ByteArray.size_append, hfs]; omega),
      byteAt_at' _ _ _ (k / 8) (by simp)]
  have hInv0 : Inv D ⟨2, 0, 0⟩ 16 := ⟨by simp, by simp [bitsVal]⟩
  obtain ⟨s', hbl, hs'⟩ := blocks_dyn D limit c p.vals.toList p.lens.toList p.cl clt lt dt p.toks.toList
    (16 + L) (8 * D.size + 7) ⟨2, 0, 0⟩ 16
    (by simp [hvs]) hcl.symm hclt (by simp [hls]) hsym
    (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_extract, hls] using h256)
    (by simpa using hlt) (by simpa using hdt) hltok hdtok h256' htoks (by rw [hX']; exact hl) hInv0
    (by simpa [allF, hdrFields] using hRd)
  rw [hX'] at hbl
  have hpos : s'.pos - s'.cnt / 8 = 2 + (dynBody p).size := by
    have := hs'.1; rw [hfs]; omega
  have hu : u32 D (2 + (dynBody p).size) = adler32 X := by
    rw [hD]
    have := u32_append_right (ByteArray.mk #[0x78, 0x01] ++ dynBody p) (be32 (adler32 X)) 0
    rw [Nat.add_zero, show (ByteArray.mk #[0x78, 0x01] ++ dynBody p).size = 2 + (dynBody p).size by
      simp [ByteArray.size_append]] at this
    rw [this, u32_be32 _ (adler32_lt _)]
  have h0 : byteAt D 0 = 0x78 := by
    rw [hD, byteAt_append_left (by simp [ByteArray.size_append]; omega),
      byteAt_append_left (by decide)]; rfl
  have h1 : byteAt D 1 = 0x01 := by
    rw [hD, byteAt_append_left (by simp [ByteArray.size_append]; omega),
      byteAt_append_left (by decide)]; rfl
  unfold zlibDecompress
  rw [ite_eq_right (by omega)]
  simp only [h0, h1]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  unfold inflateRaw
  rw [show 8 * D.size + 8 = 8 * D.size + 7 + 1 by omega, hbl]
  simp only [hpos]
  rw [ite_eq_right (by rw [hfs] at *; omega), hu]
  simp

end Png
