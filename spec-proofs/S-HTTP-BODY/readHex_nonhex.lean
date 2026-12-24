namespace VP.Chunked

def hexd (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexv (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def showHex (n : Nat) : List Char :=
  if h : n < 16 then [hexd n] else showHex (n / 16) ++ [hexd (n % 16)]
termination_by n
decreasing_by omega

/-- Read hex digits up to the first non-hex character; value and rest. -/
def readHex : Nat → List Char → Nat × List Char
  | acc, c :: r => match hexv c with
    | some d => readHex (16 * acc + d) r
    | none => (acc, c :: r)
  | acc, [] => (acc, [])

def crlf : List Char := ['\r', '\n']

/-- One chunk: hex size, CRLF, data, CRLF. -/
def chunk (d : List Char) : List Char := showHex d.length ++ crlf ++ d ++ crlf

/-- Chunked body: every chunk (non-empty), then the last chunk "0" CRLF CRLF. -/
def encode (cs : List (List Char)) : List Char := cs.flatMap chunk ++ ['0'] ++ crlf ++ crlf

/-- Decoder with fuel; returns the body and what follows the terminating CRLF. -/
def decode : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | [] => none
    | c :: _ =>
      if (hexv c).isNone then none else
      let (n, r) := readHex 0 s
      match r with
      | '\r' :: '\n' :: r =>
        if n = 0 then (match r with | '\r' :: '\n' :: rest => some ([], rest) | _ => none)
        else if n ≤ r.length then
          match r.drop n with
          | '\r' :: '\n' :: r' => (decode fuel r').map (fun p => (r.take n ++ p.1, p.2))
          | _ => none
        else none
      | _ => none

/-- A Content-Length body: exactly n characters, the rest belongs to the next message. -/
def lengthBody (n : Nat) (s : List Char) : Option (List Char × List Char) :=
  if n ≤ s.length then some (s.take n, s.drop n) else none


theorem readHex_nonhex (acc : Nat) (c : Char) (r : List Char) (h : hexv c = none) : readHex acc (c :: r) = (acc, c :: r) :=

  by
  simp [decode, hexv, readHex] at h ⊢
  <;> simp_all [readHex]
  <;> simp_all [crlf]
  <;> omega

end VP.Chunked
