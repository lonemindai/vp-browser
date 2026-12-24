import Png.Fields
/-! # The dynamic stream decodes back (VP-L3 F1 proof, part 3)

  The decoder's own loops (`decodeSym`, `readCLens`, `readLens`, `codes`, `readDynamic`,
  `blocks`, `inflateRaw`, `zlibDecompress`) walk the fields the encoder wrote, and return the
  encoder's input. -/

namespace Png

theorem symOK_spec {t : HTable} {lens rc : Array Nat} {s : Nat} (h : symOK t lens rc s = true) :
    0 < lens.getD s 0 ∧ lens.getD s 0 ≤ t.bits ∧ t.bits ≤ 15 ∧ rc.getD s 0 < 2 ^ lens.getD s 0 ∧
    ∀ j, j < 2 ^ (t.bits - lens.getD s 0) →
      (t.tab.getD (rc.getD s 0 + 2 ^ lens.getD s 0 * j) 0 >>> 4).toNat = s ∧
      (t.tab.getD (rc.getD s 0 + 2 ^ lens.getD s 0 * j) 0 &&& 15).toNat = lens.getD s 0 := by
  simp only [symOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem decodeSym_spec (src : ByteArray) (t : HTable) (lens rc : Array Nat) (sym : Nat) (s : BitState) (q : Nat)
    (h : Inv src s q) (hok : symOK t lens rc sym = true)
    (hv : bitsVal src q (lens.getD sym 0) = rc.getD sym 0) (hq : q + 16 ≤ 8 * src.size) :
    ∃ s', decodeSym src t s = .ok (sym, s') ∧ Inv src s' (q + lens.getD sym 0) := by
  obtain ⟨hl0, hlb, hb15, hr, hent⟩ := symOK_spec hok
  generalize hl : lens.getD sym 0 = l at *
  generalize hrr : rc.getD sym 0 = r at *
  obtain ⟨h1, hc1⟩ := fillAvail_spec src t.bits (by omega) 3 s q h (by omega) (by omega)
  generalize hs1 : fillAvail src t.bits 3 s = s1 at h1 hc1
  have hidx : (s1.buf &&& ((1 : UInt32) <<< t.bits.toUInt32 - 1)).toNat =
      r + 2 ^ l * bitsVal src (q + l) (t.bits - l) := by
    rw [and_mask _ _ (by omega), h1.2, bitsVal_mod _ _ _ _ hc1,
      show t.bits = l + (t.bits - l) by omega, bitsVal_add, hv, Nat.add_sub_cancel_left]
  obtain ⟨e1, e2⟩ := hent (bitsVal src (q + l) (t.bits - l)) (bitsVal_lt _ _ _)
  refine ⟨⟨s1.pos, s1.buf >>> l.toUInt32, s1.cnt - l⟩, ?_, ?_⟩
  · unfold decodeSym
    simp only [hs1, hidx, e1, e2]
    rw [if_neg (by omega), if_neg (by omega)]
  · refine ⟨by simp only; have := h1.1; omega, ?_⟩
    simp only
    rw [shr_toNat _ _ (by omega), h1.2, bitsVal_div _ _ _ _ (by omega)]

/-- One Huffman-coded field `(r, l)` = (reversed code, length) of a symbol the table accepts. -/
theorem decodeSym_field {src : ByteArray} {t : HTable} {lens rc : Array Nat} {sym : Nat} {s : BitState}
    {q E : Nat} {rest : List (Nat × Nat)}
    (h : Inv src s q) (hok : symOK t lens rc sym = true)
    (hR : Rd src E q ((rc.getD sym 0, lens.getD sym 0) :: rest)) :
    ∃ s', decodeSym src t s = .ok (sym, s') ∧ Inv src s' (q + lens.getD sym 0) ∧
      Rd src E (q + lens.getD sym 0) rest := by
  obtain ⟨hv, hR', _, _, hq⟩ := hR.peel
  obtain ⟨s', h1, h2⟩ := decodeSym_spec src t lens rc sym s q h hok hv (by omega)
  exact ⟨s', h1, h2, hR'⟩

/-- One plain field `(v, w)`. -/
theorem getBits_field {src : ByteArray} {s : BitState} {q E v w : Nat} {rest : List (Nat × Nat)}
    (h : Inv src s q) (hR : Rd src E q ((v, w) :: rest)) :
    ∃ s', getBits src s w = .ok (v, s') ∧ Inv src s' (q + w) ∧ Rd src E (q + w) rest := by
  obtain ⟨hv, hR', _, hw, hq⟩ := hR.peel
  obtain ⟨s', h1, h2⟩ := getBits_spec src s q w h hw (by omega)
  exact ⟨s', hv ▸ h1, h2, hR'⟩

/-! ## Code lengths of the code-length code -/

theorem readCLens_spec (src : ByteArray) (E : Nat) (rest : List (Nat × Nat)) :
    ∀ (vals : List Nat) (i : Nat) (s : BitState) (q : Nat) (a : Array Nat),
    Inv src s q → Rd src E q (clFields vals ++ rest) →
    ∃ s' q', readCLens src vals.length i s a = .ok (clSet a i vals, s') ∧ Inv src s' q' ∧ Rd src E q' rest
  | [], i, s, q, a, h, hR => ⟨s, q, by simp [readCLens, clSet], h, by simpa [clFields] using hR⟩
  | v :: vs, i, s, q, a, h, hR => by
    simp only [clFields, List.map_cons, List.cons_append] at hR
    obtain ⟨s1, hg, h1, hR1⟩ := getBits_field h hR
    obtain ⟨s', q', e, h', hR'⟩ := readCLens_spec src E rest vs (i+1) s1 (q+3) _ h1 hR1
    exact ⟨s', q', by simp only [List.length_cons, readCLens, hg, clSet]; exact e, h', hR'⟩

/-! ## The 316 literal/length and distance code lengths -/

theorem readLens_spec (src : ByteArray) (clt : HTable) (cl R0 : Array Nat) (total E : Nat)
    (rest : List (Nat × Nat)) :
    ∀ (vs : List Nat) (f : Nat) (s : BitState) (q : Nat) (a : Array Nat),
    (∀ v ∈ vs, v < 16 ∧ symOK clt cl R0 v = true) →
    a.size + vs.length = total → vs.length < f →
    Inv src s q → Rd src E q (lenFields cl R0 vs ++ rest) →
    ∃ s' q', readLens src clt total f s a = .ok (a ++ vs.toArray, s') ∧ Inv src s' q' ∧ Rd src E q' rest
  | [], f+1, s, q, a, _, ha, _, h, hR => ⟨s, q, by simp at ha; simp [readLens, ha], h, by simpa [lenFields] using hR⟩
  | v :: vs, f+1, s, q, a, hvs, ha, hf, h, hR => by
    simp only [lenFields, List.map_cons, List.cons_append] at hR
    have hv := hvs v (by simp)
    obtain ⟨s1, hd, h1, hR1⟩ := decodeSym_field h hv.2 hR
    obtain ⟨s', q', e, h', hR'⟩ := readLens_spec src clt cl R0 total E rest vs f s1 _ (a.push v)
      (fun x hx => hvs x (by simp [hx])) (by simp at ha ⊢; omega) (by simp at hf; omega) h1
      (by simpa [lenFields] using hR1)
    refine ⟨s', q', ?_, h', hR'⟩
    rw [readLens, if_neg (by simp at ha; omega), hd]
    simp only [hv.1, if_true]
    rw [e]
    congr 2
    apply Array.ext' ; simp

/-! ## Tokens -/

theorem tableOK_spec {t : HTable} {lens rc : Array Nat} {n s : Nat} (h : tableOK t lens rc n = true)
    (hs : s < n) (hne : lens.getD s 0 ≠ 0) : symOK t lens rc s = true := by
  simp only [tableOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  exact (h s hs).resolve_left hne

theorem size_copyBack : ∀ (n : Nat) (out : ByteArray) (dist : Nat), (copyBack out dist n).size = out.size + n
  | 0, out, dist => by simp [copyBack]
  | n+1, out, dist => by rw [copyBack, size_copyBack n, ByteArray.size_push]; omega

theorem size_foldl_expand : ∀ (ts : List Tok) (out : ByteArray),
    (ts.foldl expandTok out).size = out.size + (ts.map tokLen).sum
  | [], out => by simp
  | .lit b :: ts, out => by
    rw [List.foldl_cons, size_foldl_expand ts]; simp [expandTok, tokLen, ByteArray.size_push]; omega
  | .ref len dist :: ts, out => by
    rw [List.foldl_cons, size_foldl_expand ts]; simp [expandTok, tokLen, size_copyBack]; omega

theorem lenBase_ge : ∀ i, i < 29 → 3 ≤ lenBase.getD i 0 := by decide

theorem toksOK_len {L1 L2 : Array Nat} : ∀ (n : Nat) (ts : List Tok), toksOK L1 L2 n ts = true →
    ts.length ≤ (ts.map tokLen).sum
  | _, [], _ => by simp
  | n, .lit b :: ts, h => by
    simp only [toksOK, Bool.and_eq_true] at h
    have := toksOK_len _ ts h.2; simp [tokLen]; omega
  | n, .ref len dist :: ts, h => by
    simp only [toksOK, tokOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h'⟩ := h
    have := toksOK_len _ ts h'; have := lenBase_ge _ hi; simp [tokLen]; omega

theorem toUInt8_toNat' (b : UInt8) : b.toNat.toUInt8 = b := by simp

/-- The body of the decoder's `codes` loop, with the recursive call as a parameter `k`
    (text copied from `Png/Decode.lean`). -/
def codesBody (src : ByteArray) (limit : Nat) (lt dt : HTable)
    (k : BitState → ByteArray → Except DecodeError (ByteArray × BitState)) (s : BitState) (out : ByteArray) :
    Except DecodeError (ByteArray × BitState) :=
    match decodeSym src lt s with
    | .error e => .error e
    | .ok (sym, s) =>
      if sym < 256 then
        if out.size ≥ limit then .error (.tooLarge "inflated data exceeds limit")
        else k s (out.push sym.toUInt8)
      else if sym = 256 then .ok (out, s)
      else
        let i := sym - 257
        if i ≥ 29 then .error (.inflate "bad length symbol") else
        match getBits src s (lenExtra.getD i 0) with
        | .error e => .error e
        | .ok (eb, s) =>
          let len := lenBase.getD i 0 + eb
          match decodeSym src dt s with
          | .error e => .error e
          | .ok (dsym, s) =>
            if dsym ≥ 30 then .error (.inflate "bad distance symbol") else
            match getBits src s (distExtra.getD dsym 0) with
            | .error e => .error e
            | .ok (db, s) =>
              let dist := distBase.getD dsym 0 + db
              if dist > out.size then .error (.inflate "distance too far back")
              else if out.size + len > limit then .error (.tooLarge "inflated data exceeds limit")
              else k s (copyBack out dist len)

/- `codes` unfolded once. Lean cannot generate equation lemmas for `codes` (it hits
   `maxRecDepth`), so the one-step unfolding is proved by `rfl` on the structural recursion. -/
set_option maxRecDepth 100000 in
theorem codes_succ (src : ByteArray) (limit : Nat) (lt dt : HTable) (f : Nat) (s : BitState) (out : ByteArray) :
    codes src limit lt dt (f+1) s out = codesBody src limit lt dt (codes src limit lt dt f) s out := by
  delta codes; rfl

theorem codes_spec (src : ByteArray) (limit : Nat) (lt dt : HTable) (c : Codes) (E : Nat)
    (rest : List (Nat × Nat)) (hlt : tableOK lt c.L1 c.R1 286 = true) (hdt : tableOK dt c.L2 c.R2 30 = true)
    (heob : c.L1.getD 256 0 ≠ 0) :
    ∀ (ts : List Tok) (f : Nat) (s : BitState) (q : Nat) (out : ByteArray),
    toksOK c.L1 c.L2 out.size ts = true → (ts.foldl expandTok out).size ≤ limit → ts.length < f →
    Inv src s q → Rd src E q (ts.flatMap (tokFields c) ++ (eobFields c ++ rest)) →
    ∃ s' q', codes src limit lt dt f s out = .ok (ts.foldl expandTok out, s') ∧ Inv src s' q' ∧ Rd src E q' rest
  | _, 0, _, _, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | [], f+1, s, q, out, _, _, _, h, hR => by
    simp only [List.flatMap_nil, List.nil_append, eobFields, List.cons_append] at hR
    have hs : symOK lt c.L1 c.R1 256 = true := tableOK_spec hlt (by omega) heob
    obtain ⟨s1, hd, h1, hR1⟩ := decodeSym_field (lens := c.L1) (rc := c.R1) h hs hR
    refine ⟨s1, _, ?_, h1, hR1⟩
    rw [codes_succ, codesBody, hd]
    simp
  | .lit b :: ts, f+1, s, q, out, hok, hlim, hf, h, hR => by
    simp only [toksOK, tokOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hb, hok'⟩ := hok
    simp only [List.flatMap_cons, tokFields, List.cons_append, List.nil_append] at hR
    have hb256 : b.toNat < 256 := b.toNat_lt
    have hs : symOK lt c.L1 c.R1 b.toNat = true := tableOK_spec hlt (by omega) hb
    obtain ⟨s1, hd, h1, hR1⟩ := decodeSym_field (lens := c.L1) (rc := c.R1) h hs hR
    have hsz := size_foldl_expand ts (out.push b)
    simp only [List.foldl_cons, expandTok] at hlim ⊢
    rw [ByteArray.size_push] at hsz
    obtain ⟨s', q', e, h', hR'⟩ := codes_spec src limit lt dt c E rest hlt hdt heob ts f s1 _ (out.push b)
      (by rw [ByteArray.size_push]; simpa [tokLen] using hok') hlim (by simp at hf; omega) h1 hR1
    refine ⟨s', q', ?_, h', hR'⟩
    rw [codes_succ, codesBody, hd]
    simp only [hb256, ↓reduceIte, show ¬ (out.size ≥ limit) by omega, toUInt8_toNat']
    exact e
  | .ref len dist :: ts, f+1, s, q, out, hok, hlim, hf, h, hR => by
    simp only [toksOK, tokOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlb⟩, hle⟩, hd⟩, hdb⟩, hde⟩, hdn⟩, hL1⟩, hL2⟩, hok'⟩ := hok
    simp only [List.flatMap_cons, tokFields, List.cons_append, List.nil_append] at hR
    generalize findSym lenBase 29 len = i at *
    generalize findSym distBase 30 dist = d at *
    have hs1 : symOK lt c.L1 c.R1 (257 + i) = true := tableOK_spec hlt (by omega) hL1
    have hs3 : symOK dt c.L2 c.R2 d = true := tableOK_spec hdt hd hL2
    obtain ⟨s1, e1, h1, hR1⟩ := decodeSym_field (lens := c.L1) (rc := c.R1) h hs1 hR
    obtain ⟨s2, e2, h2, hR2⟩ := getBits_field h1 hR1
    obtain ⟨s3, e3, h3, hR3⟩ := decodeSym_field (lens := c.L2) (rc := c.R2) h2 hs3 hR2
    obtain ⟨s4, e4, h4, hR4⟩ := getBits_field h3 hR3
    have hsz := size_foldl_expand ts (copyBack out dist len)
    simp only [List.foldl_cons, expandTok] at hlim ⊢
    rw [size_copyBack] at hsz
    obtain ⟨s', q', e, h', hR'⟩ := codes_spec src limit lt dt c E rest hlt hdt heob ts f s4 _ (copyBack out dist len)
      (by rw [size_copyBack]; simpa [tokLen] using hok') hlim (by simp at hf; omega) h4 hR4
    refine ⟨s', q', ?_, h', hR'⟩
    rw [codes_succ, codesBody, e1]
    simp only [show ¬ (257 + i < 256) by omega, show ¬ (257 + i = 256) by omega, Nat.add_sub_cancel_left,
      show ¬ (i ≥ 29) by omega, ↓reduceIte, e2, e3, show ¬ (d ≥ 30) by omega, e4, Nat.add_sub_cancel' hlb,
      Nat.add_sub_cancel' hdb, show ¬ (dist > out.size) by omega, show ¬ (out.size + len > limit) by omega]
    exact e

/-! ## The dynamic block header -/

theorem readDynamic_spec (src : ByteArray) (E : Nat) (rest : List (Nat × Nat)) (vals lens : List Nat)
    (cl : Array Nat) (clt lt dt : HTable)
    (hvl : vals.length = 19) (hcl : clSet (Array.replicate 19 0) 0 vals = cl)
    (hclt : buildTable cl false = .ok clt) (hlen : lens.length = 316)
    (hlv : ∀ v ∈ lens, v < 16 ∧ symOK clt cl (canon cl) v = true)
    (h256 : lens.toArray.getD 256 0 ≠ 0)
    (hlt : buildTable (lens.toArray.extract 0 286) true = .ok lt)
    (hdt : buildTable (lens.toArray.extract 286 316) true = .ok dt)
    (s : BitState) (q : Nat) (h : Inv src s q)
    (hR : Rd src E q ((29, 5) :: (29, 5) :: (15, 4) :: (clFields vals ++ (lenFields cl (canon cl) lens ++ rest)))) :
    ∃ s' q', readDynamic src s = .ok (lt, dt, s') ∧ Inv src s' q' ∧ Rd src E q' rest := by
  obtain ⟨s1, e1, h1, hR1⟩ := getBits_field h hR
  obtain ⟨s2, e2, h2, hR2⟩ := getBits_field h1 hR1
  obtain ⟨s3, e3, h3, hR3⟩ := getBits_field h2 hR2
  obtain ⟨s4, q4, e4, h4, hR4⟩ := readCLens_spec src E _ vals 0 s3 _ (Array.replicate 19 0) h3 hR3
  rw [hvl, hcl] at e4
  obtain ⟨s5, q5, e5, h5, hR5⟩ := readLens_spec src clt cl (canon cl) 316 E rest lens 317 s4 q4 #[] hlv
    (by simp [hlen]) (by omega) h4 hR4
  rw [Array.empty_append] at e5
  refine ⟨s5, q5, ?_, h5, hR5⟩
  have e5' : readLens src clt (29 + 257 + (29 + 1)) (29 + 257 + (29 + 1) + 1) s4
      (Array.emptyWithCapacity (29 + 257 + (29 + 1))) = .ok (lens.toArray, s5) := by
    simpa using e5
  simp only [readDynamic, bind, Except.bind, e1, e2, e3, show (15 + 4 : Nat) = 19 from rfl, e4, hclt, e5',
    h256, hlt, hdt, show (29 + 257 : Nat) = 286 from rfl, show (286 + (29 + 1) : Nat) = 316 from rfl,
    show ¬ (286 > 286 ∨ 29 + 1 > 30) by decide, ↓reduceIte, pure, Except.pure]

end Png
