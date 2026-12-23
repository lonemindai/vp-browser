--@ns VP.Chunked
--@component S-HTTP-BODY | substrate/HTTP: message body framing: hex sizes, chunked transfer coding, Content-Length bodies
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

--@thm hexv_hexd
theorem hexv_hexd (n : Nat) (h : n < 16) : hexv (hexd n) = some n
--@thm showHex_ne_nil
theorem showHex_ne_nil (n : Nat) : showHex n ≠ []
--@thm showHex_hex
theorem showHex_hex (n : Nat) : ∀ c ∈ showHex n, (hexv c).isSome = true
--@thm readHex_nonhex
theorem readHex_nonhex (acc : Nat) (c : Char) (r : List Char) (h : hexv c = none) : readHex acc (c :: r) = (acc, c :: r)
--@thm readHex_append
theorem readHex_append (acc : Nat) (ds r : List Char) (hd : ∀ c ∈ ds, (hexv c).isSome = true)
    (hr : ∀ c, r.head? = some c → hexv c = none) :
    readHex acc (ds ++ r) = ((readHex acc ds).1, r)
--@thm readHex_showHex
theorem readHex_showHex (n : Nat) : (readHex 0 (showHex n)).1 = n
--@thm chunk_length
theorem chunk_length (d : List Char) : (chunk d).length = (showHex d.length).length + d.length + 4
--@thm encode_nil
theorem encode_nil : encode [] = "0\r\n\r\n".toList
--@thm decode_last
theorem decode_last (fuel : Nat) (rest : List Char) : decode (fuel + 1) ("0\r\n\r\n".toList ++ rest) = some ([], rest)
--@thm decode_encode
theorem decode_encode (cs : List (List Char)) (rest : List Char) (h : ∀ d ∈ cs, d ≠ []) :
    decode (cs.length + 1) (encode cs ++ rest) = some (cs.flatten, rest)
--@thm decode_mono
theorem decode_mono (fuel : Nat) (s : List Char) (x : List Char × List Char) (h : decode fuel s = some x) :
    decode (fuel + 1) s = some x
--@thm decode_suffix
theorem decode_suffix (fuel : Nat) (s body rest : List Char) (h : decode fuel s = some (body, rest)) :
    ∃ pre, s = pre ++ rest
--@thm lengthBody_spec
theorem lengthBody_spec (n : Nat) (s b r : List Char) (h : lengthBody n s = some (b, r)) : b.length = n ∧ b ++ r = s
--@thm lengthBody_append
theorem lengthBody_append (b r : List Char) : lengthBody b.length (b ++ r) = some (b, r)
--@test
#guard showHex 255 = "ff".toList
#guard (readHex 0 "1aZ".toList) = (26, ['Z'])
#guard decode 10 (encode ["hello".toList, "world!".toList] ++ ['X']) = some ("helloworld!".toList, ['X'])
#guard (List.range 600).all (fun n => (readHex 0 (showHex n)).1 == n)
#guard decode 3 (encode [List.replicate 300 'a'] ++ []) = some (List.replicate 300 'a', [])
