import Http.Parser
/-!
# HTTP/1.1 messages (RFC 9112): model, well-formedness, printer, parser

Scope (see REPORT.md "Scope limits" for the full list):
* request-line `method SP request-target SP HTTP-version CRLF` (RFC 9112 §3),
  status-line `HTTP-version SP status-code SP [reason-phrase] CRLF` (§4),
  field lines `field-name ":" OWS field-value OWS CRLF` (§5), empty line;
* body framing (§6.3): status 1xx/204/304 have no body; Transfer-Encoding with the
  single coding `chunked` (§7.1, chunk extensions read and dropped, trailer section kept);
  Content-Length (repeated identical values allowed, conflicting values rejected);
  requests with neither have an empty body; responses with neither are
  close-delimited (body = rest of input).
* Line ends are CRLF only: a bare LF or bare CR is rejected. obs-fold is rejected.
-/

namespace Http
open Parser

/-! ## Byte classes (RFC 9110 §5.6.2, RFC 5234 core rules) -/

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isAlpha (c : UInt8) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
/-- tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA -/
def isTchar (c : UInt8) : Bool :=
  isDigit c || isAlpha c || c == 33 || c == 35 || c == 36 || c == 37 || c == 38 || c == 39 ||
  c == 42 || c == 43 || c == 45 || c == 46 || c == 94 || c == 95 || c == 96 || c == 124 || c == 126
/-- VCHAR: visible ASCII 0x21-0x7E. -/
def isVchar (c : UInt8) : Bool := 33 ≤ c && c ≤ 126
/-- obs-text: 0x80-0xFF. -/
def isObsText (c : UInt8) : Bool := 128 ≤ c
/-- SP / HTAB. -/
def isWS (c : UInt8) : Bool := c == 32 || c == 9
/-- field-vchar / SP / HTAB: the bytes allowed inside a field value and a reason phrase. -/
def isFieldChar (c : UInt8) : Bool := isVchar c || isObsText c || isWS c
def isHex (c : UInt8) : Bool := isDigit c || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70)

/-- ASCII lower-case. -/
def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- Case-insensitive name comparison against a lower-case ASCII string. -/
def nameIs (n : Bytes) (target : String) : Bool := n.map lower == target.toUTF8.toList

/-- Value of one hex digit. -/
def hexDigitVal (c : UInt8) : Nat :=
  if isDigit c then c.toNat - 48 else if 97 ≤ c && c ≤ 102 then c.toNat - 87 else c.toNat - 55

/-- Lower-case hex digit for `d < 16`. -/
def hexChar (d : Nat) : UInt8 := if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

def hexValAux : Nat → Bytes → Nat
  | acc, [] => acc
  | acc, c :: cs => hexValAux (acc * 16 + hexDigitVal c) cs

/-- Big-endian hex value. -/
def hexVal (s : Bytes) : Nat := hexValAux 0 s

def decValAux : Nat → Bytes → Nat
  | acc, [] => acc
  | acc, c :: cs => decValAux (acc * 10 + (c.toNat - 48)) cs

/-- Big-endian decimal value. -/
def decVal (s : Bytes) : Nat := decValAux 0 s

/-- Hex digits of `n` (fuel-bounded; fuel `n` always suffices). -/
def hexStrAux : Nat → Nat → Bytes
  | 0, n => [hexChar n]
  | fuel + 1, n => if n < 16 then [hexChar n] else hexStrAux fuel (n / 16) ++ [hexChar (n % 16)]

/-- Shortest lower-case hex numeral of `n`. -/
def toHex (n : Nat) : Bytes := hexStrAux n n

/-! ## Model -/

structure Field where
  name : Bytes
  value : Bytes

inductive StartLine where
  /-- `method SP request-target SP HTTP/major.minor` -/
  | request (method target : Bytes) (major minor : UInt8)
  /-- `HTTP/major.minor SP status-code SP reason`; `code` is the three status digits. -/
  | status (major minor : UInt8) (code : Bytes) (reason : Bytes)

inductive Body where
  /-- Unframed byte body: empty, Content-Length delimited, or close-delimited. -/
  | bytes (data : Bytes)
  /-- Chunked body: the chunk data in order (each non-empty) and the trailer fields. -/
  | chunked (chunks : List Bytes) (trailers : List Field)

structure Message where
  start : StartLine
  fields : List Field
  body : Body

/-- How the body is delimited (RFC 9112 §6.3). -/
inductive Framing where
  | none
  | length (n : Nat)
  | chunked
  | close

/-- Largest Content-Length / chunk size accepted (exclusive): 2^63. -/
def sizeLimit : Nat := 2 ^ 63

/-- A Content-Length value: 1*DIGIT, at most 18 digits (so below 10^18 < 2^63). -/
def clValue (v : Bytes) : Option Nat :=
  if v ≠ [] ∧ v.all isDigit = true ∧ v.length ≤ 18 then some (decVal v) else none

/-- Responses that never have a body: 1xx, 204, 304 (RFC 9112 §6.3 rule 1). -/
def noBody : StartLine → Bool
  | .request .. => false
  | .status _ _ code _ => code.head? == some 49 || code == [50, 48, 52] || code == [51, 48, 52]

def isRequest : StartLine → Bool
  | .request .. => true
  | .status .. => false

/-- Body framing decided from the start line and the header fields. -/
def framing (st : StartLine) (fs : List Field) : Except String Framing :=
  if noBody st then .ok .none else
  let te := fs.filter (fun f => nameIs f.name "transfer-encoding")
  let cl := fs.filter (fun f => nameIs f.name "content-length")
  if !te.isEmpty && !cl.isEmpty then .error "both Transfer-Encoding and Content-Length"
  else match te with
  | [f] => if f.value.map lower == "chunked".toUTF8.toList then .ok .chunked
           else .error "unsupported transfer coding (only a single 'chunked')"
  | _ :: _ :: _ => .error "more than one Transfer-Encoding field"
  | [] => match cl with
    | [] => if isRequest st then .ok .none else .ok .close
    | f :: rest => match clValue f.value with
      | none => .error "invalid Content-Length"
      | some n => if rest.all (fun g => clValue g.value == some n) then .ok (.length n)
                  else .error "conflicting Content-Length"

/-! ## Well-formedness -/

/-- First byte (if any) is not SP/HTAB. -/
def firstNotWS : Bytes → Bool
  | [] => true
  | c :: _ => !isWS c

/-- Last byte (if any) is not SP/HTAB. -/
def lastNotWS (v : Bytes) : Bool := firstNotWS v.reverse

/-- A field line that the grammar `field-name ":" OWS field-value OWS` can carry. -/
def FieldOK (f : Field) : Prop :=
  f.name ≠ [] ∧ (∀ c ∈ f.name, isTchar c = true) ∧
  (∀ c ∈ f.value, isFieldChar c = true) ∧ firstNotWS f.value = true ∧ lastNotWS f.value = true

def StartOK : StartLine → Prop
  | .request m t ma mi =>
    m ≠ [] ∧ (∀ c ∈ m, isTchar c = true) ∧ t ≠ [] ∧ (∀ c ∈ t, isVchar c = true) ∧
    isDigit ma = true ∧ isDigit mi = true
  | .status ma mi code reason =>
    isDigit ma = true ∧ isDigit mi = true ∧ code.length = 3 ∧ (∀ c ∈ code, isDigit c = true) ∧
    ∀ c ∈ reason, isFieldChar c = true

def BodyOK : Framing → Body → Prop
  | .none, .bytes d => d = []
  | .length n, .bytes d => d.length = n
  | .close, .bytes _ => True
  | .chunked, .chunked cs ts =>
    (∀ c ∈ cs, c ≠ [] ∧ c.length < sizeLimit) ∧ ∀ f ∈ ts, FieldOK f
  | _, _ => False

/-- A well-formed message: printable start line and fields, and a body that agrees
with the framing its own header fields announce. -/
def WF (m : Message) : Prop :=
  StartOK m.start ∧ (∀ f ∈ m.fields, FieldOK f) ∧
  ∃ fr, framing m.start m.fields = .ok fr ∧ BodyOK fr m.body

/-! ## Printer -/

def crlfB : Bytes := [13, 10]
def httpSlash : Bytes := [72, 84, 84, 80, 47]

def printStart : StartLine → Bytes
  | .request m t ma mi => m ++ 32 :: t ++ 32 :: httpSlash ++ [ma, 46, mi, 13, 10]
  | .status ma mi code reason => httpSlash ++ [ma, 46, mi, 32] ++ code ++ 32 :: reason ++ [13, 10]

def printField (f : Field) : Bytes := f.name ++ 58 :: 32 :: f.value ++ [13, 10]

def printFields (fs : List Field) : Bytes := (fs.map printField).flatten

def printChunk (c : Bytes) : Bytes := toHex c.length ++ 13 :: 10 :: c ++ [13, 10]

def printChunks (cs : List Bytes) (ts : List Field) : Bytes :=
  (cs.map printChunk).flatten ++ 48 :: 13 :: 10 :: printFields ts ++ [13, 10]

def printBody : Body → Bytes
  | .bytes d => d
  | .chunked cs ts => printChunks cs ts

def print (m : Message) : Bytes :=
  printStart m.start ++ printFields m.fields ++ 13 :: 10 :: printBody m.body

/-! ## Parser (built only from the combinators in `Http.Parser`) -/

def crlf : Parser Unit := lit crlfB

def versionP : Parser (UInt8 × UInt8) :=
  (lit httpSlash).bind fun _ =>
  (satisfy isDigit "version digit").bind fun ma =>
  (byte 46).bind fun _ =>
  (satisfy isDigit "version digit").bind fun mi =>
  Parser.pure (ma, mi)

def requestLine : Parser StartLine :=
  (takeWhile1 isTchar "method token").bind fun m =>
  (byte 32).bind fun _ =>
  (takeWhile1 isVchar "request-target").bind fun t =>
  (byte 32).bind fun _ =>
  versionP.bind fun v =>
  crlf.bind fun _ =>
  Parser.pure (.request m t v.1 v.2)

def statusLine : Parser StartLine :=
  versionP.bind fun v =>
  (byte 32).bind fun _ =>
  (satisfy isDigit "status digit").bind fun d1 =>
  (satisfy isDigit "status digit").bind fun d2 =>
  (satisfy isDigit "status digit").bind fun d3 =>
  (orElse ((byte 32).bind fun _ => takeWhile isFieldChar) (Parser.pure [])).bind fun reason =>
  crlf.bind fun _ =>
  Parser.pure (.status v.1 v.2 [d1, d2, d3] reason)

/-- Drop trailing SP/HTAB. -/
def rstrip (v : Bytes) : Bytes := (v.reverse.dropWhile isWS).reverse

def fieldLine : Parser Field :=
  (takeWhile1 isTchar "field-name").bind fun n =>
  (byte 58).bind fun _ =>
  (takeWhile isWS).bind fun _ =>
  (takeWhile isFieldChar).bind fun v =>
  crlf.bind fun _ =>
  Parser.pure ⟨n, rstrip v⟩

def fieldsP : Parser (List Field) := many fieldLine

def chunkSize : Parser Nat :=
  (takeWhile1 isHex "chunk-size").bind fun ds =>
  if hexVal ds < sizeLimit then Parser.pure (hexVal ds) else Parser.fail "chunk size too large"

/-- chunk-ext is read and dropped: after the size, only BWS ";" ... may follow. -/
def extOK (e : Bytes) : Bool :=
  match e.dropWhile isWS with
  | [] => true
  | c :: _ => c == 59

def chunkExt : Parser Unit :=
  (takeWhile isFieldChar).bind fun e =>
  if extOK e then Parser.pure () else Parser.fail "bad chunk extension"

def chunksAux : Nat → Parser (List Bytes × List Field)
  | 0 => Parser.fail "chunk fuel exhausted"
  | fuel + 1 =>
    chunkSize.bind fun n =>
    chunkExt.bind fun _ =>
    crlf.bind fun _ =>
    if n = 0 then
      fieldsP.bind fun ts => crlf.bind fun _ => Parser.pure ([], ts)
    else
      (takeN n).bind fun d => crlf.bind fun _ =>
      (chunksAux fuel).bind fun r => Parser.pure (d :: r.1, r.2)

def chunksP : Parser (List Bytes × List Field) := fun s => chunksAux (s.length + 1) s

def bodyP : Framing → Parser Body
  | .none => Parser.pure (.bytes [])
  | .length n => (takeN n).map Body.bytes
  | .close => takeAll.map Body.bytes
  | .chunked => chunksP.map fun r => Body.chunked r.1 r.2

/-- Does the input begin with `HTTP/` (a status line)? A request cannot: `/` is not a tchar. -/
def startsHTTP (s : Bytes) : Bool := s.take 5 == httpSlash

def startP : Parser StartLine := fun s =>
  if startsHTTP s then statusLine s else requestLine s

/-- One message; returns the unread rest (for pipelining). Empty lines (CRLF) before the
start line are skipped (RFC 9112 §2.2: a server SHOULD ignore at least one). -/
def messageP : Parser Message :=
  (many crlf).bind fun _ =>
  startP.bind fun st =>
  fieldsP.bind fun fs =>
  crlf.bind fun _ =>
  (lift (framing st fs)).bind fun fr =>
  (bodyP fr).bind fun b =>
  Parser.pure ⟨st, fs, b⟩

/-- Parse exactly one whole message. -/
def parse (s : Bytes) : Except String Message :=
  match messageP s with
  | .ok (m, []) => .ok m
  | .ok (_, _ :: _) => .error "trailing bytes after message"
  | .error e => .error e

end Http
