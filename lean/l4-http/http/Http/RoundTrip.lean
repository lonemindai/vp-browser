import Http.Message
/-!
# Round trip: `parse (print m) = .ok m` for every well-formed message `m`

Assembled from the combinator lemmas of `Http.Parser`; no `sorry`, core Lean only.
-/

namespace Http
open Parser

/-! ## Small facts -/

theorem stop_cons {f : UInt8 → Bool} {c : UInt8} {s : Bytes} (h : f c = false) :
    ∀ y t, c :: s = y :: t → f y = false := by
  intro y t e
  cases e
  exact h

theorem crlf_ok (s : Bytes) : crlf (13 :: 10 :: s) = .ok ((), s) := lit_ok [13, 10] s

theorem crlf_err {c : UInt8} {s : Bytes} (h : c ≠ 13) : ∃ e, crlf (c :: s) = .error e := by
  obtain ⟨e, he⟩ := byte_err (b := 13) (s := s) h
  exact ⟨e, bind_err he⟩

/-- Skipping leading empty lines reads nothing when the input starts with another byte. -/
theorem skip_ok {c : UInt8} {s : Bytes} (h : c ≠ 13) : many crlf (c :: s) = .ok ([], c :: s) := by
  obtain ⟨e, he⟩ := crlf_err (s := s) h
  simp [many, manyAux, he]

theorem length_le_flatten {γ : Type} (pr : γ → Bytes) (hpr : ∀ x, 1 ≤ (pr x).length) :
    ∀ xs : List γ, xs.length ≤ (xs.map pr).flatten.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have := hpr x
    omega

/-! ## Hex numerals -/

theorem hexChar_facts : ∀ d, d < 16 → hexDigitVal (hexChar d) = d ∧ isHex (hexChar d) = true := by
  decide

theorem hexValAux_append (a : Nat) (xs ys : Bytes) :
    hexValAux a (xs ++ ys) = hexValAux (hexValAux a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem hexStrAux_ok : ∀ fuel n, n ≤ fuel ∨ n < 16 →
    hexVal (hexStrAux fuel n) = n ∧ (∀ c ∈ hexStrAux fuel n, isHex c = true) ∧ hexStrAux fuel n ≠ [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h16 : n < 16 := by omega
    have := hexChar_facts n h16
    refine ⟨?_, ?_, ?_⟩
    · simp [hexStrAux, hexVal, hexValAux, this.1]
    · simp [hexStrAux, this.2]
    · simp [hexStrAux]
  | succ k ih =>
    intro n hn
    by_cases h16 : n < 16
    · have := hexChar_facts n h16
      refine ⟨?_, ?_, ?_⟩
      · simp [hexStrAux, h16, hexVal, hexValAux, this.1]
      · simp [hexStrAux, h16, this.2]
      · simp [hexStrAux, h16]
    · have hrec := ih (n / 16) (by omega)
      have hm := hexChar_facts (n % 16) (Nat.mod_lt _ (by decide))
      refine ⟨?_, ?_, ?_⟩
      · simp only [hexStrAux, h16, ite_false]
        unfold hexVal at hrec ⊢
        rw [hexValAux_append, hrec.1]
        simp [hexValAux, hm.1]
        omega
      · simp only [hexStrAux, h16, ite_false]
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · exact hrec.2.1 c hc
        · rw [hc]; exact hm.2
      · simp [hexStrAux, h16]

theorem toHex_ok (n : Nat) :
    hexVal (toHex n) = n ∧ (∀ c ∈ toHex n, isHex c = true) ∧ toHex n ≠ [] :=
  hexStrAux_ok n n (Or.inl (Nat.le_refl n))

/-! ## Start lines -/

theorem versionP_ok {ma mi : UInt8} (s : Bytes) (h1 : isDigit ma = true) (h2 : isDigit mi = true) :
    versionP (httpSlash ++ ma :: 46 :: mi :: s) = .ok ((ma, mi), s) := by
  unfold versionP
  rw [bind_ok (lit_ok httpSlash _), bind_ok (satisfy_ok h1), bind_ok (byte_ok 46 _),
    bind_ok (satisfy_ok h2)]
  rfl

theorem requestLine_ok (m t : Bytes) (ma mi : UInt8) (s : Bytes)
    (h : StartOK (.request m t ma mi)) :
    requestLine (m ++ 32 :: (t ++ 32 :: (httpSlash ++ ma :: 46 :: mi :: 13 :: 10 :: s))) =
      .ok (.request m t ma mi, s) := by
  obtain ⟨hm0, hm, ht0, ht, hma, hmi⟩ := h
  unfold requestLine
  rw [bind_ok (takeWhile1_ok isTchar _ m _ hm0 hm (stop_cons (by decide))),
    bind_ok (byte_ok 32 _),
    bind_ok (takeWhile1_ok isVchar _ t _ ht0 ht (stop_cons (by decide))),
    bind_ok (byte_ok 32 _),
    bind_ok (versionP_ok _ hma hmi),
    bind_ok (crlf_ok _)]
  rfl

theorem statusLine_ok (ma mi : UInt8) (code reason : Bytes) (s : Bytes)
    (h : StartOK (.status ma mi code reason)) :
    statusLine (httpSlash ++ ma :: 46 :: mi :: 32 :: (code ++ 32 :: (reason ++ 13 :: 10 :: s))) =
      .ok (.status ma mi code reason, s) := by
  obtain ⟨hma, hmi, hlen, hcode, hreason⟩ := h
  match code, hlen, hcode with
  | [d1, d2, d3], _, hcode =>
    have e1 : isDigit d1 = true := hcode d1 (by simp)
    have e2 : isDigit d2 = true := hcode d2 (by simp)
    have e3 : isDigit d3 = true := hcode d3 (by simp)
    unfold statusLine
    simp only [List.cons_append, List.nil_append]
    have hr : orElse ((byte 32).bind fun _ => takeWhile isFieldChar) (Parser.pure [])
        (32 :: (reason ++ 13 :: 10 :: s)) = .ok (reason, 13 :: 10 :: s) := by
      apply orElse_ok
      rw [bind_ok (byte_ok 32 _)]
      exact takeWhile_ok isFieldChar reason _ hreason (stop_cons (by decide))
    rw [bind_ok (versionP_ok _ hma hmi), bind_ok (byte_ok 32 _), bind_ok (satisfy_ok e1),
      bind_ok (satisfy_ok e2), bind_ok (satisfy_ok e3), bind_ok hr, bind_ok (crlf_ok _)]
    rfl

theorem startsHTTP_status (s : Bytes) : startsHTTP (httpSlash ++ s) = true := by
  simp [startsHTTP, httpSlash]

theorem startsHTTP_request (m s : Bytes) (hm0 : m ≠ []) (hm : ∀ c ∈ m, isTchar c = true) :
    startsHTTP (m ++ 32 :: s) = false := by
  have h47 : isTchar 47 = false := by decide
  match m, hm0, hm with
  | [a], _, _ => simp [startsHTTP, httpSlash]
  | [a, b], _, _ => simp [startsHTTP, httpSlash]
  | [a, b, c], _, _ => simp [startsHTTP, httpSlash]
  | [a, b, c, d], _, _ => simp [startsHTTP, httpSlash]
  | a :: b :: c :: d :: e :: t, _, hm =>
    have he : isTchar e = true := hm e (by simp)
    simp only [startsHTTP, httpSlash, List.cons_append, List.take_succ_cons, List.take_zero]
    apply Bool.eq_false_iff.mpr
    intro hq
    have : e = 47 := by simp at hq; exact hq.2.2.2.2
    rw [this, h47] at he
    exact Bool.false_ne_true he

theorem startP_ok (st : StartLine) (s : Bytes) (h : StartOK st) :
    startP (printStart st ++ s) = .ok (st, s) := by
  cases st with
  | request m t ma mi =>
    have h' := h
    obtain ⟨hm0, hm, _⟩ := h'
    simp only [printStart, List.append_assoc, List.cons_append, List.nil_append]
    unfold startP
    rw [startsHTTP_request m _ hm0 hm]
    simp only [Bool.false_eq_true, ite_false]
    exact requestLine_ok m t ma mi s h
  | status ma mi code reason =>
    simp only [printStart, List.append_assoc, List.cons_append, List.nil_append]
    unfold startP
    have hs := startsHTTP_status (ma :: 46 :: mi :: 32 :: (code ++ 32 :: (reason ++ 13 :: 10 :: s)))
    rw [hs]
    simp only [ite_true]
    exact statusLine_ok ma mi code reason s h

theorem printStart_head (st : StartLine) (s : Bytes) (h : StartOK st) :
    ∃ c t, printStart st ++ s = c :: t ∧ c ≠ 13 := by
  cases st with
  | request m t ma mi =>
    obtain ⟨hm0, hm, _⟩ := h
    match m, hm0, hm with
    | a :: m', _, hm =>
      have ha : isTchar a = true := hm a (by simp)
      refine ⟨a, _, rfl, ?_⟩
      intro e
      rw [e] at ha
      exact Bool.false_ne_true (by revert ha; decide)
  | status ma mi code reason =>
    exact ⟨72, _, rfl, by decide⟩

/-! ## Fields -/

theorem rstrip_id (v : Bytes) (h : lastNotWS v = true) : rstrip v = v := by
  unfold rstrip
  unfold lastNotWS at h
  cases hr : v.reverse with
  | nil =>
    have : v = [] := List.reverse_eq_nil_iff.mp hr
    simp [this]
  | cons c t =>
    rw [hr] at h
    simp only [firstNotWS, Bool.not_eq_true'] at h
    simp only [List.dropWhile, h]
    rw [← hr, List.reverse_reverse]

theorem fieldLine_ok (f : Field) (hf : FieldOK f) (r : Bytes) :
    fieldLine (printField f ++ r) = .ok (f, r) := by
  obtain ⟨name, value⟩ := f
  obtain ⟨hn0, hn, hv, hfirst, hlast⟩ := hf
  simp only [printField, List.append_assoc, List.cons_append, List.nil_append]
  unfold fieldLine
  have hws : takeWhile isWS (32 :: (value ++ 13 :: 10 :: r)) = .ok ([32], value ++ 13 :: 10 :: r) := by
    have := takeWhile_ok isWS [32] (value ++ 13 :: 10 :: r) (by decide) (by
      intro y t e
      cases value with
      | nil => simp at e; rw [← e.1]; decide
      | cons v vs =>
        simp at e
        rw [← e.1]
        simpa [firstNotWS] using hfirst)
    simpa using this
  rw [bind_ok (takeWhile1_ok isTchar _ name _ hn0 hn (stop_cons (by decide))),
    bind_ok (byte_ok 58 _), bind_ok hws,
    bind_ok (takeWhile_ok isFieldChar value _ hv (stop_cons (by decide))),
    bind_ok (crlf_ok _), rstrip_id value hlast]
  rfl

theorem fieldLine_stop (r : Bytes) : ∃ e, fieldLine (13 :: 10 :: r) = .error e := by
  obtain ⟨e, he⟩ := takeWhile1_err isTchar "field-name" 13 (10 :: r) (by decide)
  exact ⟨e, bind_err he⟩

theorem printField_len (f : Field) : 1 ≤ (printField f).length := by
  simp [printField]; omega

theorem fieldsP_ok (fs : List Field) (h : ∀ f ∈ fs, FieldOK f) (r : Bytes) :
    fieldsP (printFields fs ++ 13 :: 10 :: r) = .ok (fs, 13 :: 10 :: r) := by
  unfold fieldsP printFields
  apply many_ok fieldLine printField FieldOK (fun x hx r => fieldLine_ok x hx r) _ (fieldLine_stop r) fs h
  have := length_le_flatten printField printField_len fs
  simp only [List.length_append]
  omega

/-! ## Bodies -/

theorem chunkSize_ok (n : Nat) (s : Bytes) (h : n < sizeLimit) :
    chunkSize (toHex n ++ 13 :: s) = .ok (n, 13 :: s) := by
  obtain ⟨hv, hx, hne⟩ := toHex_ok n
  unfold chunkSize
  rw [bind_ok (takeWhile1_ok isHex _ _ _ hne hx (stop_cons (by decide))), hv]
  simp [h, Parser.pure]

theorem chunkSize_zero (s : Bytes) : chunkSize (48 :: 13 :: s) = .ok (0, 13 :: s) := by
  unfold chunkSize
  have := takeWhile1_ok isHex "chunk-size" [48] (13 :: s) (by simp) (by decide) (stop_cons (by decide))
  simp only [List.cons_append, List.nil_append] at this
  rw [bind_ok this]
  rfl

theorem chunkExt_ok (s : Bytes) : chunkExt (13 :: s) = .ok ((), 13 :: s) := by
  unfold chunkExt
  have := takeWhile_ok isFieldChar [] (13 :: s) (by simp) (stop_cons (by decide))
  simp only [List.nil_append] at this
  rw [bind_ok this]
  rfl

theorem printChunk_len (c : Bytes) : 1 ≤ (printChunk c).length := by
  simp [printChunk]; omega

theorem chunksAux_ok (ts : List Field) (hts : ∀ f ∈ ts, FieldOK f) (r : Bytes) :
    ∀ (cs : List Bytes) (fuel : Nat), cs.length < fuel →
    (∀ c ∈ cs, c ≠ [] ∧ c.length < sizeLimit) →
    chunksAux fuel ((cs.map printChunk).flatten ++ 48 :: 13 :: 10 :: (printFields ts ++ 13 :: 10 :: r)) =
      .ok ((cs, ts), r) := by
  intro cs
  induction cs with
  | nil =>
    intro fuel hf _
    match fuel, hf with
    | k + 1, _ =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append]
      unfold chunksAux
      rw [bind_ok (chunkSize_zero _), bind_ok (chunkExt_ok _), bind_ok (crlf_ok _)]
      simp only [ite_true]
      rw [bind_ok (fieldsP_ok ts hts r), bind_ok (crlf_ok _)]
      rfl
  | cons c cs ih =>
    intro fuel hf hcs
    match fuel, hf with
    | k + 1, hf =>
      have hc := hcs c (by simp)
      have hcs' : ∀ d ∈ cs, d ≠ [] ∧ d.length < sizeLimit := fun d hd => hcs d (by simp [hd])
      have hlen0 : c.length ≠ 0 := by
        intro e; exact hc.1 (List.eq_nil_of_length_eq_zero e)
      simp only [List.map_cons, List.flatten_cons, printChunk, List.append_assoc, List.cons_append,
        List.nil_append]
      unfold chunksAux
      rw [bind_ok (chunkSize_ok _ _ hc.2), bind_ok (chunkExt_ok _), bind_ok (crlf_ok _)]
      simp only [hlen0, ite_false]
      rw [bind_ok (takeN_ok _ c _ rfl), bind_ok (crlf_ok _),
        bind_ok (ih k (by simp at hf; omega) hcs')]
      rfl

theorem chunksP_ok (cs : List Bytes) (ts : List Field)
    (hcs : ∀ c ∈ cs, c ≠ [] ∧ c.length < sizeLimit) (hts : ∀ f ∈ ts, FieldOK f) :
    chunksP (printChunks cs ts) = .ok ((cs, ts), []) := by
  unfold chunksP printChunks
  simp only [List.append_assoc, List.cons_append]
  apply chunksAux_ok ts hts [] cs _ _ hcs
  have := length_le_flatten printChunk printChunk_len cs
  simp only [List.length_append]
  omega

theorem bodyP_ok (fr : Framing) (b : Body) (h : BodyOK fr b) :
    bodyP fr (printBody b) = .ok (b, []) := by
  cases fr <;> cases b <;> simp only [BodyOK] at h
  case none.bytes d => subst h; rfl
  case length.bytes n d =>
    simp only [bodyP, printBody]
    have := takeN_ok n d [] h
    simp only [List.append_nil] at this
    exact map_ok this
  case close.bytes d => exact map_ok (takeAll_ok d)
  case chunked.chunked cs ts => exact map_ok (chunksP_ok cs ts h.1 h.2)

/-! ## The round-trip theorem -/

theorem messageP_print (m : Message) (h : WF m) : messageP (print m) = .ok (m, []) := by
  obtain ⟨st, fs, b⟩ := m
  obtain ⟨hst, hfs, fr, hfr, hb⟩ := h
  unfold messageP print
  simp only [List.append_assoc]
  obtain ⟨c, t, ect, hc⟩ := printStart_head st (printFields fs ++ 13 :: 10 :: printBody b) hst
  rw [bind_ok (ect ▸ skip_ok (s := t) hc : many crlf (printStart st ++ _) = _)]
  rw [bind_ok (startP_ok st _ hst), bind_ok (fieldsP_ok fs hfs _), bind_ok (crlf_ok _)]
  simp only at hfr
  rw [hfr, bind_ok (lift_ok fr _), bind_ok (bodyP_ok fr b hb)]
  rfl

/-- **Round trip.** For every well-formed HTTP/1.1 message `m`, parsing its printed
bytes gives back exactly `m`. -/
theorem parse_print (m : Message) (h : WF m) : parse (print m) = .ok m := by
  unfold parse
  rw [messageP_print m h]

/-! ## Non-vacuity: `WF` holds for concrete messages -/

/-- `GET / HTTP/1.1` with no fields and no body. -/
def exReq : Message := ⟨.request [71, 69, 84] [47] 49 49, [], .bytes []⟩
/-- `HTTP/1.1 200 OK` with no fields and a close-delimited body `hi`. -/
def exResp : Message := ⟨.status 49 49 [50, 48, 48] [79, 75], [], .bytes [104, 105]⟩

theorem exReq_WF : WF exReq := by
  refine ⟨?_, fun f hf => (by cases hf), .none, rfl, rfl⟩
  refine ⟨by simp, ?_, by simp, ?_, by decide, by decide⟩
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h <;> subst h <;> decide
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; decide

theorem exResp_WF : WF exResp := by
  refine ⟨?_, fun f hf => (by cases hf), .close, rfl, trivial⟩
  refine ⟨by decide, by decide, rfl, ?_, ?_⟩
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h <;> subst h <;> decide
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h <;> subst h <;> decide

theorem exReq_roundtrip : parse (print exReq) = .ok exReq := parse_print exReq exReq_WF
theorem exResp_roundtrip : parse (print exResp) = .ok exResp := parse_print exResp exResp_WF

end Http
