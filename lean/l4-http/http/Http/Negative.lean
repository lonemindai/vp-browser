import Http.RoundTrip
/-!
# Negative controls, proven for all inputs of the stated shape

* Bad CRLF: a start line or a field line ended by a bare LF is rejected, whatever follows.
* Conflicting Content-Length: no accepted message carries two Content-Length values that differ.
* Oversized chunk size: a chunk size at or above 2^63 is rejected; no accepted chunk size reaches it.
* A false theorem: the round trip without the well-formedness hypothesis is refuted in Lean.
-/

namespace Http
open Parser

theorem bind_eq_ok {α β : Type} {p : Parser α} {f : α → Parser β} {s : Bytes} {r : β × Bytes}
    (h : p.bind f s = .ok r) : ∃ a s', p s = .ok (a, s') ∧ f a s' = .ok r := by
  unfold Parser.bind at h
  split at h
  · rename_i a s' hp
    exact ⟨a, s', hp, h⟩
  · cases h

/-- `isOkB r` is `true` exactly when `r` is a success. -/
def isOkB {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

theorem parse_err_of {s : Bytes} (h : ∃ e, messageP s = .error e) : isOkB (parse s) = false := by
  obtain ⟨e, he⟩ := h
  simp [parse, he, isOkB]

/-! ## Bad CRLF -/

/-- Start line with its final CRLF replaced by a bare LF. -/
def printStartLF : StartLine → Bytes
  | .request m t ma mi => m ++ 32 :: t ++ 32 :: httpSlash ++ [ma, 46, mi, 10]
  | .status ma mi code reason => httpSlash ++ [ma, 46, mi, 32] ++ code ++ 32 :: reason ++ [10]

theorem startP_bare_lf (st : StartLine) (h : StartOK st) (s : Bytes) :
    ∃ e, startP (printStartLF st ++ s) = .error e := by
  have h10 : (10 : UInt8) ≠ 13 := by decide
  cases st with
  | request m t ma mi =>
    obtain ⟨hm0, hm, ht0, ht, hma, hmi⟩ := h
    simp only [printStartLF, List.append_assoc, List.cons_append, List.nil_append]
    unfold startP
    rw [startsHTTP_request m _ hm0 hm]
    simp only [Bool.false_eq_true, ite_false]
    unfold requestLine
    rw [bind_ok (takeWhile1_ok isTchar _ m _ hm0 hm (stop_cons (by decide))),
      bind_ok (byte_ok 32 _),
      bind_ok (takeWhile1_ok isVchar _ t _ ht0 ht (stop_cons (by decide))),
      bind_ok (byte_ok 32 _),
      bind_ok (versionP_ok _ hma hmi)]
    obtain ⟨e, he⟩ := crlf_err (s := s) h10
    exact ⟨e, bind_err he⟩
  | status ma mi code reason =>
    obtain ⟨hma, hmi, hlen, hcode, hreason⟩ := h
    simp only [printStartLF, List.append_assoc, List.cons_append, List.nil_append]
    unfold startP
    rw [startsHTTP_status]
    simp only [ite_true]
    match code, hlen, hcode with
    | [d1, d2, d3], _, hcode =>
      have e1 : isDigit d1 = true := hcode d1 (by simp)
      have e2 : isDigit d2 = true := hcode d2 (by simp)
      have e3 : isDigit d3 = true := hcode d3 (by simp)
      unfold statusLine
      simp only [List.cons_append, List.nil_append]
      have hr : orElse ((byte 32).bind fun _ => takeWhile isFieldChar) (Parser.pure [])
          (32 :: (reason ++ 10 :: s)) = .ok (reason, 10 :: s) := by
        apply orElse_ok
        rw [bind_ok (byte_ok 32 _)]
        exact takeWhile_ok isFieldChar reason _ hreason (stop_cons (by decide))
      rw [bind_ok (versionP_ok _ hma hmi), bind_ok (byte_ok 32 _), bind_ok (satisfy_ok e1),
        bind_ok (satisfy_ok e2), bind_ok (satisfy_ok e3), bind_ok hr]
      obtain ⟨e, he⟩ := crlf_err (s := s) h10
      exact ⟨e, bind_err he⟩

theorem printStartLF_head (st : StartLine) (s : Bytes) (h : StartOK st) :
    ∃ c t, printStartLF st ++ s = c :: t ∧ c ≠ 13 := by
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

/-- **Bad CRLF, start line.** For every printable start line, ending it with a bare LF
instead of CRLF makes `parse` fail, whatever bytes follow. -/
theorem parse_rejects_start_bare_lf (st : StartLine) (h : StartOK st) (rest : Bytes) :
    isOkB (parse (printStartLF st ++ rest)) = false := by
  apply parse_err_of
  obtain ⟨c, t, ect, hc⟩ := printStartLF_head st rest h
  obtain ⟨e, he⟩ := startP_bare_lf st h rest
  refine ⟨e, ?_⟩
  unfold messageP
  rw [bind_ok (ect ▸ skip_ok (s := t) hc : many crlf (printStartLF st ++ rest) = _), bind_err he]

theorem fieldLine_bare_lf (f : Field) (hf : FieldOK f) (r : Bytes) :
    ∃ e, fieldLine (f.name ++ 58 :: 32 :: (f.value ++ 10 :: r)) = .error e := by
  obtain ⟨name, value⟩ := f
  obtain ⟨hn0, hn, hv, hfirst, hlast⟩ := hf
  unfold fieldLine
  have hws : takeWhile isWS (32 :: (value ++ 10 :: r)) = .ok ([32], value ++ 10 :: r) := by
    have := takeWhile_ok isWS [32] (value ++ 10 :: r) (by decide) (by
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
    bind_ok (takeWhile_ok isFieldChar value _ hv (stop_cons (by decide)))]
  obtain ⟨e, he⟩ := crlf_err (s := r) (c := 10) (by decide)
  exact ⟨e, bind_err he⟩

/-- **Bad CRLF, field line.** After any printable start line and any printable fields, a field
line ended by a bare LF makes `parse` fail, whatever bytes follow. -/
theorem parse_rejects_field_bare_lf (st : StartLine) (hst : StartOK st)
    (fs : List Field) (hfs : ∀ f ∈ fs, FieldOK f) (f : Field) (hf : FieldOK f) (rest : Bytes) :
    isOkB (parse (printStart st ++ printFields fs ++ f.name ++ 58 :: 32 :: f.value ++ 10 :: rest)) = false := by
  apply parse_err_of
  simp only [List.append_assoc, List.cons_append]
  have hbad := fieldLine_bare_lf f hf rest
  have hfields : fieldsP (printFields fs ++ (f.name ++ 58 :: 32 :: (f.value ++ 10 :: rest))) =
      .ok (fs, f.name ++ 58 :: 32 :: (f.value ++ 10 :: rest)) := by
    unfold fieldsP printFields
    apply many_ok fieldLine printField FieldOK (fun x hx r => fieldLine_ok x hx r) _ hbad fs hfs
    have := length_le_flatten printField printField_len fs
    simp only [List.length_append]
    omega
  obtain ⟨n0, nt, hn⟩ : ∃ a t, f.name = a :: t := by
    cases hname : f.name with
    | nil => exact absurd hname hf.1
    | cons a t => exact ⟨a, t, rfl⟩
  have ha : isTchar n0 = true := hf.2.1 n0 (by simp [hn])
  have hn13 : n0 ≠ 13 := by
    intro e; rw [e] at ha; exact Bool.false_ne_true (by revert ha; decide)
  obtain ⟨e, he⟩ := crlf_err (c := n0) (s := nt ++ 58 :: 32 :: (f.value ++ 10 :: rest)) hn13
  refine ⟨e, ?_⟩
  obtain ⟨c, t, ect, hc⟩ := printStart_head st (printFields fs ++ (f.name ++ 58 :: 32 :: (f.value ++ 10 :: rest))) hst
  unfold messageP
  rw [bind_ok (ect ▸ skip_ok (s := t) hc : many crlf (printStart st ++ _) = _),
    bind_ok (startP_ok st _ hst), bind_ok hfields, hn]
  simp only [List.cons_append]
  rw [bind_err he]

/-! ## Conflicting Content-Length -/

/-- `true` when the field is named Content-Length (case-insensitive). -/
def isCL (f : Field) : Bool := nameIs f.name "content-length"

/-- Two Content-Length fields whose values are valid numbers that differ. -/
def ConflictingCL (fs : List Field) : Prop :=
  ∃ f g, f ∈ fs.filter isCL ∧ g ∈ fs.filter isCL ∧ ∃ n k, clValue f.value = some n ∧
    clValue g.value = some k ∧ n ≠ k

theorem framing_rejects_conflict (st : StartLine) (fs : List Field) (h : ConflictingCL fs) :
    noBody st = true ∨ ∃ e, framing st fs = .error e := by
  by_cases hnb : noBody st = true
  · exact Or.inl hnb
  · right
    obtain ⟨f, g, hf, hg, n, k, hfn, hgk, hnk⟩ := h
    have hnb' : noBody st = false := by simpa using hnb
    unfold framing
    simp only [hnb', Bool.false_eq_true, ite_false]
    generalize hte : fs.filter (fun f => nameIs f.name "transfer-encoding") = te
    generalize hcl : fs.filter (fun f => nameIs f.name "content-length") = cl
    have hf' : f ∈ cl := by rw [← hcl]; exact hf
    have hg' : g ∈ cl := by rw [← hcl]; exact hg
    cases cl with
    | nil => simp at hf'
    | cons c rest =>
      cases te with
      | cons t ts =>
        cases ts with
        | nil => exact ⟨_, by simp; rfl⟩
        | cons _ _ => exact ⟨_, by simp; rfl⟩
      | nil =>
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        cases hc : clValue c.value with
        | none => exact ⟨_, rfl⟩
        | some v =>
          simp only
          have hall : (rest.all fun g => clValue g.value == some v) = false := by
            have hfv : f = c ∨ f ∈ rest := by simpa using hf'
            have hgv : g = c ∨ g ∈ rest := by simpa using hg'
            apply Bool.eq_false_iff.mpr
            intro hA
            have hA' := List.all_eq_true.mp hA
            have kf : clValue f.value = some v := by
              rcases hfv with e | e
              · rw [e]; exact hc
              · simpa using hA' f e
            have kg : clValue g.value = some v := by
              rcases hgv with e | e
              · rw [e]; exact hc
              · simpa using hA' g e
            rw [hfn] at kf; rw [hgk] at kg
            injection kf with kf; injection kg with kg
            exact hnk (kf.trans kg.symm)
          simp [hall]

theorem messageP_framing {s : Bytes} {m : Message} {r : Bytes} (h : messageP s = .ok (m, r)) :
    ∃ fr, framing m.start m.fields = .ok fr := by
  unfold messageP at h
  obtain ⟨_, s1, _, h⟩ := bind_eq_ok h
  obtain ⟨st, s2, _, h⟩ := bind_eq_ok h
  obtain ⟨fs, s3, _, h⟩ := bind_eq_ok h
  obtain ⟨_, s4, _, h⟩ := bind_eq_ok h
  obtain ⟨fr, s5, hl, h⟩ := bind_eq_ok h
  obtain ⟨b, s6, _, h⟩ := bind_eq_ok h
  simp only [Parser.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hm, _⟩ := h
  subst hm
  refine ⟨fr, ?_⟩
  unfold lift at hl
  split at hl
  · rename_i a ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at hl
    rw [ha, hl.1]
  · cases hl

/-- **Conflicting Content-Length.** No input parses to a message (outside 1xx/204/304, where
RFC 9112 §6.3 ignores the fields) that carries two Content-Length values that differ. -/
theorem parse_rejects_conflicting_cl (s : Bytes) (m : Message) (h : parse s = .ok m)
    (hc : ConflictingCL m.fields) : noBody m.start = true := by
  unfold parse at h
  split at h
  · rename_i m' hp
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨fr, hfr⟩ := messageP_framing hp
    rcases framing_rejects_conflict m'.start m'.fields hc with hnb | ⟨e, he⟩
    · exact hnb
    · rw [hfr] at he; cases he
  · cases h
  · cases h

/-! ## Oversized chunk size -/

/-- **Oversized chunk size.** A chunk size whose value is at least 2^63 is rejected,
for every spelling of it (any number of hex digits) and whatever follows. -/
theorem chunkSize_rejects_oversized (ds : Bytes) (c : UInt8) (r : Bytes)
    (hne : ds ≠ []) (hx : ∀ d ∈ ds, isHex d = true) (hc : isHex c = false)
    (hbig : sizeLimit ≤ hexVal ds) : ∃ e, chunkSize (ds ++ c :: r) = .error e := by
  unfold chunkSize
  rw [bind_ok (takeWhile1_ok isHex _ ds _ hne hx (stop_cons hc))]
  have : ¬ hexVal ds < sizeLimit := by omega
  simp [this, Parser.fail]

/-- Every chunk size the parser accepts is below 2^63. -/
theorem chunkSize_bound (s : Bytes) (n : Nat) (r : Bytes) (h : chunkSize s = .ok (n, r)) :
    n < sizeLimit := by
  unfold chunkSize at h
  obtain ⟨ds, s', _, h⟩ := bind_eq_ok h
  by_cases hb : hexVal ds < sizeLimit
  · simp only [hb, ite_true, Parser.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hb
  · simp [hb, Parser.fail] at h

/-- The 16-digit size `ffffffffffffffff` (2^64 - 1, llhttp's overflow boundary) is rejected. -/
theorem chunkSize_rejects_ffff (r : Bytes) :
    ∃ e, chunkSize ([102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102] ++ 13 :: r) = .error e :=
  chunkSize_rejects_oversized _ 13 r (by simp) (by decide) (by decide) (by decide)

/-! ## A false theorem, refuted -/

/-- A message whose method is a single space: not well-formed (`SP` is not a tchar). -/
def badMsg : Message := ⟨.request [32] [47] 49 49, [], .bytes []⟩

/-- The round trip **without** the well-formedness hypothesis is false. -/
theorem roundtrip_false_without_WF : ¬ ∀ m : Message, parse (print m) = .ok m := by
  intro H
  have h := H badMsg
  have e : ∃ e, messageP (print badMsg) = .error e := by
    have hp : print badMsg = 32 :: 32 :: 47 :: 32 :: (httpSlash ++ [49, 46, 49, 13, 10, 13, 10]) := rfl
    rw [hp]
    unfold messageP
    rw [bind_ok (skip_ok (by decide))]
    have hs : startsHTTP (32 :: 32 :: 47 :: 32 :: (httpSlash ++ [49, 46, 49, 13, 10, 13, 10])) = false := by
      decide
    have hr : ∃ e, startP (32 :: 32 :: 47 :: 32 :: (httpSlash ++ [49, 46, 49, 13, 10, 13, 10])) = .error e := by
      unfold startP
      rw [hs]
      simp only [Bool.false_eq_true, ite_false]
      unfold requestLine
      obtain ⟨e, he⟩ := takeWhile1_err isTchar "method token" 32
        (32 :: 47 :: 32 :: (httpSlash ++ [49, 46, 49, 13, 10, 13, 10])) (by decide)
      exact ⟨e, bind_err he⟩
    obtain ⟨e, he⟩ := hr
    exact ⟨e, bind_err he⟩
  obtain ⟨e, he⟩ := e
  unfold parse at h
  rw [he] at h
  cases h

end Http
