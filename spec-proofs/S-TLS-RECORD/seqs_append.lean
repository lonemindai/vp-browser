namespace VP.TlsRecord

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


theorem seqs_append (start a b : Nat) : seqs start (a + b) = seqs start a ++ seqs (start + a) b :=
 by
  induction a
  all_goals simp [seqs, frag]
  <;> omega

end VP.TlsRecord
