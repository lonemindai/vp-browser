--@ns VP.TlsRecord
--@component S-TLS-RECORD | substrate/network: TLS 1.3 record framing (header, length bound, fragmentation, sequence numbers); AEAD stays HACL*
/-- Record: content type byte, payload bytes. Wire: type, 0x03 0x03, 16-bit big-endian length, payload. -/
structure Rec where
  ctype : Nat
  payload : List Nat
  deriving DecidableEq, Repr

def maxLen : Nat := 16384 + 256

def enc (r : Rec) : List Nat := [r.ctype, 3, 3, r.payload.length / 256, r.payload.length % 256] ++ r.payload

def dec : List Nat → Option (Rec × List Nat)
  | t :: 3 :: 3 :: hi :: lo :: rest =>
    let n := hi * 256 + lo
    if n ≤ maxLen && n ≤ rest.length then some (⟨t, rest.take n⟩, rest.drop n) else none
  | _ => none

/-- Split application data into records of at most `m` bytes (m > 0). -/
def frag (m : Nat) (t : Nat) (d : List Nat) : List Rec :=
  if h : d = [] then [] else
  if hm : m = 0 then [⟨t, d⟩] else
  ⟨t, d.take m⟩ :: frag m t (d.drop m)
termination_by d.length
decreasing_by simp_wf; have : 0 < d.length := List.length_pos_iff.mpr h; omega

def decAll : Nat → List Nat → Option (List Rec)
  | 0, _ => none
  | _, [] => some []
  | fuel + 1, s => match dec s with
    | some (r, rest) => (decAll fuel rest).map (r :: ·)
    | none => none

/-- Per-record nonce input: the 64-bit sequence number, incremented per record, never reused. -/
def seqs (start : Nat) (n : Nat) : List Nat := List.range' start n

def Fits (r : Rec) : Prop := r.payload.length ≤ maxLen

--@thm enc_length
theorem enc_length (r : Rec) : (enc r).length = r.payload.length + 5
--@thm dec_enc
theorem dec_enc (r : Rec) (rest : List Nat) (h : Fits r) : dec (enc r ++ rest) = some (r, rest)
--@thm dec_fits
theorem dec_fits (s rest : List Nat) (r : Rec) (h : dec s = some (r, rest)) : Fits r
--@thm dec_consumes
theorem dec_consumes (s rest : List Nat) (r : Rec) (h : dec s = some (r, rest)) : (enc r).length + rest.length = s.length
--@thm frag_flatten
theorem frag_flatten (m t : Nat) (d : List Nat) : ((frag m t d).map (·.payload)).flatten = d
--@thm frag_bound
theorem frag_bound (m t : Nat) (d : List Nat) (hm : 0 < m) : ∀ r ∈ frag m t d, r.payload.length ≤ m
--@thm frag_nonempty
theorem frag_nonempty (m t : Nat) (d : List Nat) : ∀ r ∈ frag m t d, r.payload ≠ []
--@thm frag_type
theorem frag_type (m t : Nat) (d : List Nat) : ∀ r ∈ frag m t d, r.ctype = t
--@thm frag_count
theorem frag_count (m t : Nat) (d : List Nat) (hm : 0 < m) : (frag m t d).length = (d.length + m - 1) / m
--@thm decAll_encAll
theorem decAll_encAll (rs : List Rec) (h : ∀ r ∈ rs, Fits r) : decAll (rs.length + 1) (rs.flatMap enc) = some rs
--@thm seqs_nodup
theorem seqs_nodup (start n : Nat) : (seqs start n).Nodup
--@thm seqs_append
theorem seqs_append (start a b : Nat) : seqs start (a + b) = seqs start a ++ seqs (start + a) b
--@test
#guard dec (enc ⟨23, [1, 2, 3]⟩ ++ [9]) = some (⟨23, [1, 2, 3]⟩, [9])
#guard (frag 2 23 [1, 2, 3, 4, 5]).map (·.payload) = [[1, 2], [3, 4], [5]]
#guard decAll 4 ((frag 2 23 [1, 2, 3, 4, 5]).flatMap enc) = some (frag 2 23 [1, 2, 3, 4, 5])
#guard (List.range 9).all (fun n => (List.range 4).all (fun m => (frag (m + 1) 0 (List.range n)).length == (n + m) / (m + 1)))
#guard dec [23, 3, 3, 0, 5, 1, 2] = none
