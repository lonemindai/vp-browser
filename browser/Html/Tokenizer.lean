import Html.Entities

/-!
# VP-B1: a WHATWG HTML tokenizer (named subset), pure Lean 4 core

Source of truth: WHATWG HTML Living Standard §13.2.5 "Tokenization" as fetched 2026-12-06
(sources/spec/parsing.html, sha256 df208b52…; extracted text sources/spec/tokenizer-section.txt).

Design for totality (bar 2):
* `run` is structurally recursive on the input `List Char`; every state handler is a plain,
  non-recursive function. "Reconsume in state X" is a direct call of X's handler on the same
  character. Handlers are defined in an order where every reconsume edge points to an earlier
  definition (the one spec cycle, attribute name <-> after attribute name, is broken by inlining
  the after-attribute-name branches for the characters that cause the reconsume).
* The spec's two look-ahead steps ("next few characters are '--', DOCTYPE, [CDATA[" and
  "next six characters are PUBLIC/SYSTEM") and the named-character-reference longest match are
  done one character at a time with a small buffer (`kw`, `nm`), so every step consumes exactly
  one character. No `partial`, no well-founded recursion, no fuel.

Out of subset: script data states (§13.2.5.4, 13.2.5.15–31) and CDATA section states
(§13.2.5.69–71). Asking to start in one of them returns `.error (.unsupportedInitialState _)`.
Markup "<![CDATA[" in HTML content is in subset (it is a bogus comment there, per §13.2.5.42,
since the tokenizer has no adjusted current node in a foreign namespace).
-/

namespace Html

/-- Non-character tokens. -/
inductive Item where
  | doctype (name : Option String) (publicId : Option String) (systemId : Option String) (forceQuirks : Bool)
  | startTag (name : String) (attrs : List (String × String)) (selfClosing : Bool)
  | endTag (name : String)
  | comment (data : String)
  | pi (target : String) (data : String)
  deriving Repr, DecidableEq, Inhabited

/-- Output tokens: an item, or a run of character data (adjacent characters coalesced). -/
inductive Tok where
  | item (i : Item)
  | chars (data : String)
  deriving Repr, DecidableEq, Inhabited

/-- What one tokenizer step may do to the output: emit a character, emit an item, or report a
parse error (by its WHATWG error code). -/
inductive Act where
  | ch (c : Char)
  | tok (i : Item)
  | err (code : String)
  deriving Repr, DecidableEq, Inhabited

/-- Tokenizer states (implemented subset, plus two helper states for the incremental look-ahead). -/
inductive St where
  | data | rcdata | rawtext | plaintext
  | tagOpen | endTagOpen | tagName
  | rcdataLt | rcdataEndOpen | rcdataEndName
  | rawtextLt | rawtextEndOpen | rawtextEndName
  | beforeAttrName | attrName | afterAttrName | beforeAttrValue
  | attrValueDq | attrValueSq | attrValueUnq | afterAttrValueQuoted | selfClosingStartTag
  | bogusComment | markupDeclOpen
  | commentStart | commentStartDash | comment | commentLt | commentLtBang | commentLtBangDash
  | commentLtBangDashDash | commentEndDash | commentEnd | commentEndBang
  | doctype | beforeDoctypeName | doctypeName | afterDoctypeName | afterDoctypeNameKw
  | afterDoctypePublicKw | beforeDoctypePublicId | doctypePublicIdDq | doctypePublicIdSq
  | afterDoctypePublicId | betweenDoctypeIds | afterDoctypeSystemKw | beforeDoctypeSystemId
  | doctypeSystemIdDq | doctypeSystemIdSq | afterDoctypeSystemId | bogusDoctype
  | piOpen | piTarget | afterPiTarget | piData | piQuestionable
  | charRef | namedCharRef | ambiguousAmp | numericCharRef | hexCharRefStart | hexCharRef | decCharRef
  deriving Repr, DecidableEq, Inhabited

/-- Tokenizer machine state. `acts` is the output so far, newest first. -/
structure M where
  st : St := .data
  ret : St := .data
  acts : List Act := []
  tEnd : Bool := false
  tName : String := ""
  tSelf : Bool := false
  tAttrs : Array (String × String) := #[]
  aOpen : Bool := false
  aName : String := ""
  aVal : String := ""
  aDup : Bool := false
  cmt : String := ""
  dName : Option String := none
  dPub : Option String := none
  dSys : Option String := none
  dQuirks : Bool := false
  tmp : String := ""
  kw : List Char := []
  code : Nat := 0
  lastStart : Option String := none
  piTgt : String := ""
  piDat : String := ""
  nm : List Char := []
  best : Option (Nat × String) := none
  deriving Inhabited

/-! ## Character classes (WHATWG Infra) -/

def isWs (c : Char) : Bool := c == '\t' || c == '\n' || c == '\x0C' || c == ' '
def isUpperA (c : Char) : Bool := 65 ≤ c.toNat && c.toNat ≤ 90
def isLowerA (c : Char) : Bool := 97 ≤ c.toNat && c.toNat ≤ 122
def isAlpha (c : Char) : Bool := isUpperA c || isLowerA c
def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57
def isAlnum (c : Char) : Bool := isAlpha c || isDigit c
def isUpperHex (c : Char) : Bool := 65 ≤ c.toNat && c.toNat ≤ 70
def isLowerHex (c : Char) : Bool := 97 ≤ c.toNat && c.toNat ≤ 102
def isHex (c : Char) : Bool := isDigit c || isUpperHex c || isLowerHex c
/-- ASCII lowercase (add 0x20 to an ASCII upper alpha). -/
def lowerA (c : Char) : Char := if isUpperA c then Char.ofNat (c.toNat + 32) else c
def replacementChar : Char := '�'

def isNoncharNat (n : Nat) : Bool :=
  (0xFDD0 ≤ n && n ≤ 0xFDEF) || (n ≤ 0x10FFFF && (n % 0x10000 == 0xFFFE || n % 0x10000 == 0xFFFF))
def isControlNat (n : Nat) : Bool := n ≤ 0x1F || (0x7F ≤ n && n ≤ 0x9F)
def isAsciiWsNat (n : Nat) : Bool := n == 0x09 || n == 0x0A || n == 0x0C || n == 0x0D || n == 0x20

/-- The C1 remapping table of §13.2.5.84 (numeric character reference end state). -/
def c1Map (n : Nat) : Nat :=
  match n with
  | 0x80 => 0x20AC | 0x82 => 0x201A | 0x83 => 0x0192 | 0x84 => 0x201E | 0x85 => 0x2026
  | 0x86 => 0x2020 | 0x87 => 0x2021 | 0x88 => 0x02C6 | 0x89 => 0x2030 | 0x8A => 0x0160
  | 0x8B => 0x2039 | 0x8C => 0x0152 | 0x8E => 0x017D | 0x91 => 0x2018 | 0x92 => 0x2019
  | 0x93 => 0x201C | 0x94 => 0x201D | 0x95 => 0x2022 | 0x96 => 0x2013 | 0x97 => 0x2014
  | 0x98 => 0x02DC | 0x99 => 0x2122 | 0x9A => 0x0161 | 0x9B => 0x203A | 0x9C => 0x0153
  | 0x9E => 0x017E | 0x9F => 0x0178
  | n => n

/-! ## Named character references -/

/-- Decimal digits to a number (structural fold; no core string parsing, see Closure.lean). -/
def digitsVal (ds : List Char) : Nat := ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0

/-- Code point field "D D ..." (decimal, space separated) to the replacement string. -/
def cpsToString : List Char → List Char → String → String
  | [], cur, acc => if cur = [] then acc else acc.push (Char.ofNat (digitsVal cur.reverse))
  | ' ' :: cs, cur, acc =>
    cpsToString cs [] (if cur = [] then acc else acc.push (Char.ofNat (digitsVal cur.reverse)))
  | c :: cs, cur, acc => cpsToString cs (c :: cur) acc

/-- One line "name<TAB>codepoints" to an entry. -/
def entityOfLine (l : List Char) : Option (List Char × String) :=
  let name := l.takeWhile (· ≠ '\t')
  match l.dropWhile (· ≠ '\t') with
  | _ :: rest => some (name, cpsToString rest [] "")
  | [] => none

/-- Split the table text into lines (structural on the input; `cur` is the reversed line). -/
def entityLines : List Char → List Char → List (List Char × String) → List (List Char × String)
  | [], cur, acc => (match entityOfLine cur.reverse with | some e => e :: acc | none => acc).reverse
  | '\n' :: cs, cur, acc =>
    entityLines cs [] (match entityOfLine cur.reverse with | some e => e :: acc | none => acc)
  | c :: cs, cur, acc => entityLines cs (c :: cur) acc

/-- The 2,231 WHATWG named character references, parsed once from `entityData`. -/
def entities : Array (List Char × String) := (entityLines entityData.toList [] []).toArray

def entityPrefix (k : List Char) : Bool := entities.any (fun e => k.isPrefixOf e.1)
def entityLookup (k : List Char) : Option String := (entities.find? (fun e => e.1 == k)).map (·.2)

/-! ## Output helpers -/

namespace M
@[inline] def chr (m : M) (c : Char) : M := { m with acts := .ch c :: m.acts }
def chrs (m : M) (s : List Char) : M := s.foldl chr m
@[inline] def err (m : M) (e : String) : M := { m with acts := .err e :: m.acts }
@[inline] def tok (m : M) (t : Item) : M := { m with acts := .tok t :: m.acts }
@[inline] def go (m : M) (s : St) : M := { m with st := s }

def newTag (m : M) (isEnd : Bool) : M :=
  { m with tEnd := isEnd, tName := "", tSelf := false, tAttrs := #[], aOpen := false,
           aName := "", aVal := "", aDup := false }
def finishAttr (m : M) : M :=
  if m.aOpen && !m.aDup then { m with tAttrs := m.tAttrs.push (m.aName, m.aVal), aOpen := false }
  else { m with aOpen := false }
def startAttr (m : M) : M := { m.finishAttr with aOpen := true, aName := "", aVal := "", aDup := false }
/-- Leaving the attribute name state: duplicate check (§13.2.5.33 note). -/
def leaveAttrName (m : M) : M :=
  if m.tAttrs.any (·.1 == m.aName) then { (m.err "duplicate-attribute") with aDup := true } else m
def emitTag (m : M) : M :=
  let m := m.finishAttr
  if m.tEnd then
    let m := if m.tAttrs.size > 0 then m.err "end-tag-with-attributes" else m
    let m := if m.tSelf then m.err "end-tag-with-trailing-solidus" else m
    m.tok (.endTag m.tName)
  else
    { (m.tok (.startTag m.tName m.tAttrs.toList m.tSelf)) with lastStart := some m.tName }
def appropriate (m : M) : Bool := m.tEnd && m.lastStart == some m.tName
def emitComment (m : M) : M := m.tok (.comment m.cmt)
def newDoctype (m : M) : M := { m with dName := none, dPub := none, dSys := none, dQuirks := false }
def emitDoctype (m : M) : M := m.tok (.doctype m.dName m.dPub m.dSys m.dQuirks)
def quirks (m : M) : M := { m with dQuirks := true }
def pushName (m : M) (c : Char) : M := { m with dName := some ((m.dName.getD "").push c) }
def pushPub (m : M) (c : Char) : M := { m with dPub := some ((m.dPub.getD "").push c) }
def pushSys (m : M) (c : Char) : M := { m with dSys := some ((m.dSys.getD "").push c) }
end M

open M

def inAttr (s : St) : Bool := s == .attrValueDq || s == .attrValueSq || s == .attrValueUnq

/-- "Flush code points consumed as a character reference". -/
def flushRef (m : M) (s : List Char) : M :=
  if inAttr m.ret then { m with aVal := s.foldl String.push m.aVal } else m.chrs s

/-! ## State handlers (each consumes the given character; reconsume = direct call) -/

-- 13.2.5.1
def dataH (m : M) (c : Char) : M :=
  if c == '&' then { m with ret := .data, st := .charRef, tmp := "&" }
  else if c == '<' then m.go .tagOpen
  else if c == '\x00' then (m.err "unexpected-null-character").chr c
  else m.chr c

-- 13.2.5.2
def rcdataH (m : M) (c : Char) : M :=
  if c == '&' then { m with ret := .rcdata, st := .charRef, tmp := "&" }
  else if c == '<' then m.go .rcdataLt
  else if c == '\x00' then (m.err "unexpected-null-character").chr replacementChar
  else m.chr c

-- 13.2.5.3
def rawtextH (m : M) (c : Char) : M :=
  if c == '<' then m.go .rawtextLt
  else if c == '\x00' then (m.err "unexpected-null-character").chr replacementChar
  else m.chr c

-- 13.2.5.5
def plaintextH (m : M) (c : Char) : M :=
  if c == '\x00' then (m.err "unexpected-null-character").chr replacementChar
  else m.chr c

-- 13.2.5.8
def tagNameH (m : M) (c : Char) : M :=
  if isWs c then m.go .beforeAttrName
  else if c == '/' then m.go .selfClosingStartTag
  else if c == '>' then (m.emitTag).go .data
  else if isUpperA c then { m with tName := m.tName.push (lowerA c) }
  else if c == '\x00' then { (m.err "unexpected-null-character") with tName := m.tName.push replacementChar }
  else { m with tName := m.tName.push c }

-- 13.2.5.41
def bogusCommentH (m : M) (c : Char) : M :=
  if c == '>' then m.emitComment.go .data
  else if c == '\x00' then { (m.err "unexpected-null-character") with cmt := m.cmt.push replacementChar }
  else { m with cmt := m.cmt.push c }

-- 13.2.5.9
def rcdataLtH (m : M) (c : Char) : M :=
  if c == '/' then { m with tmp := "", st := .rcdataEndOpen }
  else rcdataH ((m.chr '<').go .rcdata) c
-- 13.2.5.11
def rcdataEndNameH (m : M) (c : Char) : M :=
  if isWs c && m.appropriate then m.go .beforeAttrName
  else if c == '/' && m.appropriate then m.go .selfClosingStartTag
  else if c == '>' && m.appropriate then m.emitTag.go .data
  else if isUpperA c then { m with tName := m.tName.push (lowerA c), tmp := m.tmp.push c }
  else if isLowerA c then { m with tName := m.tName.push c, tmp := m.tmp.push c }
  else rcdataH (((m.chr '<').chr '/').chrs m.tmp.toList |>.go .rcdata) c
-- 13.2.5.10
def rcdataEndOpenH (m : M) (c : Char) : M :=
  if isAlpha c then rcdataEndNameH ((m.newTag true).go .rcdataEndName) c
  else rcdataH (((m.chr '<').chr '/').go .rcdata) c

-- 13.2.5.12
def rawtextLtH (m : M) (c : Char) : M :=
  if c == '/' then { m with tmp := "", st := .rawtextEndOpen }
  else rawtextH ((m.chr '<').go .rawtext) c
-- 13.2.5.14
def rawtextEndNameH (m : M) (c : Char) : M :=
  if isWs c && m.appropriate then m.go .beforeAttrName
  else if c == '/' && m.appropriate then m.go .selfClosingStartTag
  else if c == '>' && m.appropriate then m.emitTag.go .data
  else if isUpperA c then { m with tName := m.tName.push (lowerA c), tmp := m.tmp.push c }
  else if isLowerA c then { m with tName := m.tName.push c, tmp := m.tmp.push c }
  else rawtextH (((m.chr '<').chr '/').chrs m.tmp.toList |>.go .rawtext) c
-- 13.2.5.13
def rawtextEndOpenH (m : M) (c : Char) : M :=
  if isAlpha c then rawtextEndNameH ((m.newTag true).go .rawtextEndName) c
  else rawtextH (((m.chr '<').chr '/').go .rawtext) c

-- 13.2.5.33 (the reconsume into "after attribute name" is inlined for ws, '/', '>')
def attrNameH (m : M) (c : Char) : M :=
  if isWs c then m.leaveAttrName.go .afterAttrName
  else if c == '/' then m.leaveAttrName.go .selfClosingStartTag
  else if c == '>' then m.leaveAttrName.emitTag.go .data
  else if c == '=' then m.leaveAttrName.go .beforeAttrValue
  else if isUpperA c then { m with aName := m.aName.push (lowerA c) }
  else if c == '\x00' then { (m.err "unexpected-null-character") with aName := m.aName.push replacementChar }
  else if c == '"' || c == '\'' || c == '<' then
    { (m.err "unexpected-character-in-attribute-name") with aName := m.aName.push c }
  else { m with aName := m.aName.push c }

-- 13.2.5.34
def afterAttrNameH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '/' then m.go .selfClosingStartTag
  else if c == '=' then m.go .beforeAttrValue
  else if c == '>' then m.emitTag.go .data
  else attrNameH (m.startAttr.go .attrName) c

-- 13.2.5.32
def beforeAttrNameH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '/' || c == '>' then afterAttrNameH (m.go .afterAttrName) c
  else if c == '=' then
    { (m.err "unexpected-equals-sign-before-attribute-name").startAttr with aName := "=", st := .attrName }
  else attrNameH (m.startAttr.go .attrName) c

-- 13.2.5.36
def attrValueDqH (m : M) (c : Char) : M :=
  if c == '"' then m.go .afterAttrValueQuoted
  else if c == '&' then { m with ret := .attrValueDq, st := .charRef, tmp := "&" }
  else if c == '\x00' then { (m.err "unexpected-null-character") with aVal := m.aVal.push replacementChar }
  else { m with aVal := m.aVal.push c }
-- 13.2.5.37
def attrValueSqH (m : M) (c : Char) : M :=
  if c == '\'' then m.go .afterAttrValueQuoted
  else if c == '&' then { m with ret := .attrValueSq, st := .charRef, tmp := "&" }
  else if c == '\x00' then { (m.err "unexpected-null-character") with aVal := m.aVal.push replacementChar }
  else { m with aVal := m.aVal.push c }
-- 13.2.5.38
def attrValueUnqH (m : M) (c : Char) : M :=
  if isWs c then m.go .beforeAttrName
  else if c == '&' then { m with ret := .attrValueUnq, st := .charRef, tmp := "&" }
  else if c == '>' then m.emitTag.go .data
  else if c == '\x00' then { (m.err "unexpected-null-character") with aVal := m.aVal.push replacementChar }
  else if c == '"' || c == '\'' || c == '<' || c == '=' || c == '`' then
    { (m.err "unexpected-character-in-unquoted-attribute-value") with aVal := m.aVal.push c }
  else { m with aVal := m.aVal.push c }

-- 13.2.5.35
def beforeAttrValueH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '"' then m.go .attrValueDq
  else if c == '\'' then m.go .attrValueSq
  else if c == '>' then (m.err "missing-attribute-value").emitTag.go .data
  else attrValueUnqH (m.go .attrValueUnq) c

-- 13.2.5.39
def afterAttrValueQuotedH (m : M) (c : Char) : M :=
  if isWs c then m.go .beforeAttrName
  else if c == '/' then m.go .selfClosingStartTag
  else if c == '>' then m.emitTag.go .data
  else beforeAttrNameH ((m.err "missing-whitespace-between-attributes").go .beforeAttrName) c

-- 13.2.5.40
def selfClosingH (m : M) (c : Char) : M :=
  if c == '>' then { m with tSelf := true }.emitTag.go .data
  else beforeAttrNameH ((m.err "unexpected-solidus-in-tag").go .beforeAttrName) c

-- 13.2.5.45
def commentH (m : M) (c : Char) : M :=
  if c == '<' then { m with cmt := m.cmt.push c, st := .commentLt }
  else if c == '-' then m.go .commentEndDash
  else if c == '\x00' then { (m.err "unexpected-null-character") with cmt := m.cmt.push replacementChar }
  else { m with cmt := m.cmt.push c }
-- 13.2.5.50
def commentEndDashH (m : M) (c : Char) : M :=
  if c == '-' then m.go .commentEnd
  else commentH { m with cmt := m.cmt.push '-', st := .comment } c
-- 13.2.5.51
def commentEndH (m : M) (c : Char) : M :=
  if c == '>' then m.emitComment.go .data
  else if c == '!' then m.go .commentEndBang
  else if c == '-' then { m with cmt := m.cmt.push '-' }
  else commentH { m with cmt := m.cmt ++ "--", st := .comment } c
-- 13.2.5.52
def commentEndBangH (m : M) (c : Char) : M :=
  if c == '-' then { m with cmt := m.cmt ++ "--!", st := .commentEndDash }
  else if c == '>' then (m.err "incorrectly-closed-comment").emitComment.go .data
  else commentH { m with cmt := m.cmt ++ "--!", st := .comment } c
-- 13.2.5.43
def commentStartH (m : M) (c : Char) : M :=
  if c == '-' then m.go .commentStartDash
  else if c == '>' then (m.err "abrupt-closing-of-empty-comment").emitComment.go .data
  else commentH (m.go .comment) c
-- 13.2.5.44
def commentStartDashH (m : M) (c : Char) : M :=
  if c == '-' then m.go .commentEnd
  else if c == '>' then (m.err "abrupt-closing-of-empty-comment").emitComment.go .data
  else commentH { m with cmt := m.cmt.push '-', st := .comment } c
-- 13.2.5.46
def commentLtH (m : M) (c : Char) : M :=
  if c == '!' then { m with cmt := m.cmt.push c, st := .commentLtBang }
  else if c == '<' then { m with cmt := m.cmt.push c }
  else commentH (m.go .comment) c
-- 13.2.5.47
def commentLtBangH (m : M) (c : Char) : M :=
  if c == '-' then m.go .commentLtBangDash else commentH (m.go .comment) c
-- 13.2.5.48
def commentLtBangDashH (m : M) (c : Char) : M :=
  if c == '-' then m.go .commentLtBangDashDash else commentEndDashH (m.go .commentEndDash) c
-- 13.2.5.49
def commentLtBangDashDashH (m : M) (c : Char) : M :=
  if c == '>' then commentEndH (m.go .commentEnd) c
  else commentEndH ((m.err "nested-comment").go .commentEnd) c

-- 13.2.5.68
def bogusDoctypeH (m : M) (c : Char) : M :=
  if c == '>' then m.emitDoctype.go .data
  else if c == '\x00' then m.err "unexpected-null-character"
  else m
-- 13.2.5.54
def beforeDoctypeNameH (m : M) (c : Char) : M :=
  if isWs c then m
  else if isUpperA c then (m.newDoctype.pushName (lowerA c)).go .doctypeName
  else if c == '\x00' then ((m.err "unexpected-null-character").newDoctype.pushName replacementChar).go .doctypeName
  else if c == '>' then (m.err "missing-doctype-name").newDoctype.quirks.emitDoctype.go .data
  else (m.newDoctype.pushName c).go .doctypeName
-- 13.2.5.53
def doctypeH (m : M) (c : Char) : M :=
  if isWs c then m.go .beforeDoctypeName
  else if c == '>' then beforeDoctypeNameH (m.go .beforeDoctypeName) c
  else beforeDoctypeNameH ((m.err "missing-whitespace-before-doctype-name").go .beforeDoctypeName) c
-- 13.2.5.55
def doctypeNameH (m : M) (c : Char) : M :=
  if isWs c then m.go .afterDoctypeName
  else if c == '>' then m.emitDoctype.go .data
  else if isUpperA c then m.pushName (lowerA c)
  else if c == '\x00' then (m.err "unexpected-null-character").pushName replacementChar
  else m.pushName c
/-- 13.2.5.56 "Anything else", one character at a time: the six-character look-ahead for
PUBLIC / SYSTEM (ASCII case-insensitive) is matched incrementally in `kw`. On a mismatch the
spec reconsumes the first buffered character in the bogus DOCTYPE state; the buffered characters
are ASCII letters, which that state ignores, so reconsuming only the current character is
equivalent. -/
def doctypeKwH (m : M) (c : Char) : M :=
  let k := m.kw ++ [lowerA c]
  if k == "public".toList then { m with kw := [], st := .afterDoctypePublicKw }
  else if k == "system".toList then { m with kw := [], st := .afterDoctypeSystemKw }
  else if k.isPrefixOf "public".toList || k.isPrefixOf "system".toList then
    { m with kw := k, st := .afterDoctypeNameKw }
  else bogusDoctypeH { (m.err "invalid-character-sequence-after-doctype-name") with
                        dQuirks := true, kw := [], st := .bogusDoctype } c
-- 13.2.5.56
def afterDoctypeNameH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '>' then m.emitDoctype.go .data
  else doctypeKwH { m with kw := [] } c
-- 13.2.5.57
def afterDoctypePublicKwH (m : M) (c : Char) : M :=
  if isWs c then m.go .beforeDoctypePublicId
  else if c == '"' then { (m.err "missing-whitespace-after-doctype-public-keyword") with dPub := some "", st := .doctypePublicIdDq }
  else if c == '\'' then { (m.err "missing-whitespace-after-doctype-public-keyword") with dPub := some "", st := .doctypePublicIdSq }
  else if c == '>' then (m.err "missing-doctype-public-identifier").quirks.emitDoctype.go .data
  else bogusDoctypeH ((m.err "missing-quote-before-doctype-public-identifier").quirks.go .bogusDoctype) c
-- 13.2.5.58
def beforeDoctypePublicIdH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '"' then { m with dPub := some "", st := .doctypePublicIdDq }
  else if c == '\'' then { m with dPub := some "", st := .doctypePublicIdSq }
  else if c == '>' then (m.err "missing-doctype-public-identifier").quirks.emitDoctype.go .data
  else bogusDoctypeH ((m.err "missing-quote-before-doctype-public-identifier").quirks.go .bogusDoctype) c
-- 13.2.5.59 / 13.2.5.60
def doctypePublicIdQH (q : Char) (m : M) (c : Char) : M :=
  if c == q then m.go .afterDoctypePublicId
  else if c == '\x00' then (m.err "unexpected-null-character").pushPub replacementChar
  else if c == '>' then (m.err "abrupt-doctype-public-identifier").quirks.emitDoctype.go .data
  else m.pushPub c
-- 13.2.5.65 / 13.2.5.66
def doctypeSystemIdQH (q : Char) (m : M) (c : Char) : M :=
  if c == q then m.go .afterDoctypeSystemId
  else if c == '\x00' then (m.err "unexpected-null-character").pushSys replacementChar
  else if c == '>' then (m.err "abrupt-doctype-system-identifier").quirks.emitDoctype.go .data
  else m.pushSys c
-- 13.2.5.61
def afterDoctypePublicIdH (m : M) (c : Char) : M :=
  if isWs c then m.go .betweenDoctypeIds
  else if c == '>' then m.emitDoctype.go .data
  else if c == '"' then { (m.err "missing-whitespace-between-doctype-public-and-system-identifiers") with dSys := some "", st := .doctypeSystemIdDq }
  else if c == '\'' then { (m.err "missing-whitespace-between-doctype-public-and-system-identifiers") with dSys := some "", st := .doctypeSystemIdSq }
  else bogusDoctypeH ((m.err "missing-quote-before-doctype-system-identifier").quirks.go .bogusDoctype) c
-- 13.2.5.62
def betweenDoctypeIdsH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '>' then m.emitDoctype.go .data
  else if c == '"' then { m with dSys := some "", st := .doctypeSystemIdDq }
  else if c == '\'' then { m with dSys := some "", st := .doctypeSystemIdSq }
  else bogusDoctypeH ((m.err "missing-quote-before-doctype-system-identifier").quirks.go .bogusDoctype) c
-- 13.2.5.63
def afterDoctypeSystemKwH (m : M) (c : Char) : M :=
  if isWs c then m.go .beforeDoctypeSystemId
  else if c == '"' then { (m.err "missing-whitespace-after-doctype-system-keyword") with dSys := some "", st := .doctypeSystemIdDq }
  else if c == '\'' then { (m.err "missing-whitespace-after-doctype-system-keyword") with dSys := some "", st := .doctypeSystemIdSq }
  else if c == '>' then (m.err "missing-doctype-system-identifier").quirks.emitDoctype.go .data
  else bogusDoctypeH ((m.err "missing-quote-before-doctype-system-identifier").quirks.go .bogusDoctype) c
-- 13.2.5.64
def beforeDoctypeSystemIdH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '"' then { m with dSys := some "", st := .doctypeSystemIdDq }
  else if c == '\'' then { m with dSys := some "", st := .doctypeSystemIdSq }
  else if c == '>' then (m.err "missing-doctype-system-identifier").quirks.emitDoctype.go .data
  else bogusDoctypeH ((m.err "missing-quote-before-doctype-system-identifier").quirks.go .bogusDoctype) c
-- 13.2.5.67
def afterDoctypeSystemIdH (m : M) (c : Char) : M :=
  if isWs c then m
  else if c == '>' then m.emitDoctype.go .data
  else bogusDoctypeH ((m.err "unexpected-character-after-doctype-system-identifier").go .bogusDoctype) c

/-- "Convert the temporary buffer to a comment": data = "?" ++ temporary buffer. -/
def M.tmpToComment (m : M) : M := { m with cmt := "?" ++ m.tmp }
-- 13.2.5.75
def piDataH (m : M) (c : Char) : M :=
  if c == '?' then m.go .piQuestionable
  else if c == '>' then (m.tok (.pi m.piTgt m.piDat)).go .data
  else { m with piDat := m.piDat.push c }
-- 13.2.5.74
def afterPiTargetH (m : M) (c : Char) : M :=
  if isWs c then m else piDataH (m.go .piData) c
-- 13.2.5.73
def piTargetH (m : M) (c : Char) : M :=
  if isWs c || c == '?' || c == '>' then
    let t := m.tmp.toList.map lowerA
    if t == "xml".toList || t == "xml-stylesheet".toList then
      bogusCommentH ((m.err "disallowed-processing-instruction-target").tmpToComment.go .bogusComment) c
    else afterPiTargetH { m with piTgt := m.tmp, piDat := "", st := .afterPiTarget } c
  else if isAlnum c || c == '-' || c == '_' then { m with tmp := m.tmp.push c }
  else bogusCommentH ((m.err "invalid-processing-instruction-target").tmpToComment.go .bogusComment) c
-- 13.2.5.72
def piOpenH (m : M) (c : Char) : M :=
  if isAlpha c || c == '_' then piTargetH (m.go .piTarget) c
  else bogusCommentH ((m.err "invalid-first-character-of-processing-instruction-target").tmpToComment.go .bogusComment) c
-- 13.2.5.76
def piQuestionableH (m : M) (c : Char) : M :=
  if c == '>' then (m.tok (.pi m.piTgt m.piDat)).go .data
  else piDataH { m with piDat := m.piDat.push '?', st := .piData } c

/-- Reconsume in the return state (one of data, RCDATA, the three attribute value states). -/
def retH (m : M) (c : Char) : M :=
  match m.ret with
  | .rcdata => rcdataH (m.go .rcdata) c
  | .attrValueDq => attrValueDqH (m.go .attrValueDq) c
  | .attrValueSq => attrValueSqH (m.go .attrValueSq) c
  | .attrValueUnq => attrValueUnqH (m.go .attrValueUnq) c
  | _ => dataH (m.go .data) c

/-- 13.2.5.84 numeric character reference end state (consumes nothing; caller reconsumes). -/
def numEnd (m : M) : M :=
  let n := m.code
  let (m, n) :=
    if n == 0 then (m.err "null-character-reference", 0xFFFD)
    else if n > 0x10FFFF then (m.err "character-reference-outside-unicode-range", 0xFFFD)
    else if 0xD800 ≤ n && n ≤ 0xDFFF then (m.err "surrogate-character-reference", 0xFFFD)
    else (m, n)
  let m := if isNoncharNat n then m.err "noncharacter-character-reference" else m
  let (m, n) :=
    if n == 0x0D || (isControlNat n && !isAsciiWsNat n) then (m.err "control-character-reference", c1Map n)
    else (m, n)
  { (flushRef m [Char.ofNat n]) with st := m.ret }

/-- Saturating update of the character reference code (any value above 0x10FFFF behaves the same). -/
def bumpCode (code base digit : Nat) : Nat := min (code * base + digit) 0x110000

-- 13.2.5.79
def ambiguousAmpH (m : M) (c : Char) : M :=
  if isAlnum c then flushRef m [c]
  else if c == ';' then retH (m.err "unknown-named-character-reference") c
  else retH m c

/-- Resolve a named character reference once the buffer `nm` can no longer grow.
`next` is the next input character after the buffer (`none` at end of file). Sets `st` to the
return state or to the ambiguous ampersand state; the caller reconsumes `next` there. -/
def resolveNamed (m : M) (next : Option Char) : M :=
  match m.best with
  | some (n, r) =>
    let matched := m.nm.take n
    let extras := m.nm.drop n
    let lastSemi := matched.getLast? == some ';'
    let nxt := match extras with | e :: _ => some e | [] => next
    let hist := inAttr m.ret && !lastSemi &&
      (match nxt with | some x => x == '=' || isAlnum x | none => false)
    let m' := { m with nm := [], best := none, st := m.ret }
    if hist then flushRef m' ('&' :: m.nm)
    else
      let m' := if lastSemi then m' else m'.err "missing-semicolon-after-character-reference"
      -- the extra buffered characters are ASCII alphanumerics; in every return state they are
      -- appended / emitted as-is, which is what `flushRef` does
      flushRef (flushRef m' r.toList) extras
  | none => { (flushRef m ('&' :: m.nm)) with nm := [], best := none, st := .ambiguousAmp }

-- 13.2.5.78 (longest match, one character at a time)
def namedCharRefH (m : M) (c : Char) : M :=
  let k := m.nm ++ [c]
  if entityPrefix k then
    { m with nm := k, best := match entityLookup k with | some r => some (k.length, r) | none => m.best }
  else
    let m' := resolveNamed m (some c)
    if m'.st == .ambiguousAmp then ambiguousAmpH m' c else retH m' c

-- 13.2.5.83
def decCharRefH (m : M) (c : Char) : M :=
  if isDigit c then { m with code := bumpCode m.code 10 (c.toNat - 0x30) }
  else if c == ';' then numEnd m
  else retH (numEnd (m.err "missing-semicolon-after-character-reference")) c
-- 13.2.5.82
def hexCharRefH (m : M) (c : Char) : M :=
  if isDigit c then { m with code := bumpCode m.code 16 (c.toNat - 0x30) }
  else if isUpperHex c then { m with code := bumpCode m.code 16 (c.toNat - 0x37) }
  else if isLowerHex c then { m with code := bumpCode m.code 16 (c.toNat - 0x57) }
  else if c == ';' then numEnd m
  else retH (numEnd (m.err "missing-semicolon-after-character-reference")) c
-- 13.2.5.81
def hexCharRefStartH (m : M) (c : Char) : M :=
  if isHex c then hexCharRefH (m.go .hexCharRef) c
  else retH (flushRef (m.err "absence-of-digits-in-numeric-character-reference") m.tmp.toList) c
-- 13.2.5.80
def numericCharRefH (m : M) (c : Char) : M :=
  let m := { m with code := 0 }
  if c == 'x' || c == 'X' then { m with tmp := m.tmp.push c, st := .hexCharRefStart }
  else if isDigit c then decCharRefH (m.go .decCharRef) c
  else retH (flushRef (m.err "absence-of-digits-in-numeric-character-reference") m.tmp.toList) c
-- 13.2.5.77
def charRefH (m : M) (c : Char) : M :=
  if isAlnum c then namedCharRefH { m with nm := [], best := none, st := .namedCharRef } c
  else if c == '#' then { m with tmp := m.tmp.push c, st := .numericCharRef }
  else retH (flushRef m m.tmp.toList) c

-- 13.2.5.6
def tagOpenH (m : M) (c : Char) : M :=
  if c == '!' then { m with kw := [], st := .markupDeclOpen }
  else if c == '/' then m.go .endTagOpen
  else if isAlpha c then tagNameH ((m.newTag false).go .tagName) c
  else if c == '?' then { m with tmp := "", st := .piOpen }
  else dataH (((m.err "invalid-first-character-of-tag-name").chr '<').go .data) c
-- 13.2.5.7
def endTagOpenH (m : M) (c : Char) : M :=
  if isAlpha c then tagNameH ((m.newTag true).go .tagName) c
  else if c == '>' then (m.err "missing-end-tag-name").go .data
  else bogusCommentH { (m.err "invalid-first-character-of-tag-name") with cmt := "", st := .bogusComment } c

/-- 13.2.5.42, one character at a time. `kw` holds the characters consumed after "<!". -/
def markupDeclOpenH (m : M) (c : Char) : M :=
  let k := m.kw ++ [c]
  if k == ['-', '-'] then { m with kw := [], cmt := "", st := .commentStart }
  else if k == ['-'] then { m with kw := k }
  else if k.map lowerA == "doctype".toList then { m with kw := [], st := .doctype }
  else if (k.map lowerA).isPrefixOf "doctype".toList then { m with kw := k }
  else if k == "[CDATA[".toList then
    { (m.err "cdata-in-html-content") with kw := [], cmt := "[CDATA[", st := .bogusComment }
  else if k.isPrefixOf "[CDATA[".toList then { m with kw := k }
  else
    -- no match: the buffered characters (from "-", "doctype", "[CDATA[") contain no '>' or NUL,
    -- so putting them in the comment and reconsuming only `c` equals the spec's bogus comment run
    bogusCommentH { (m.err "incorrectly-opened-comment") with
                      kw := [], cmt := String.ofList m.kw, st := .bogusComment } c

/-! ## The machine -/

/-- One tokenizer step on one input character (dispatch on the current state). -/
def step (m : M) (c : Char) : M :=
  match m.st with
  | .data => dataH m c
  | .rcdata => rcdataH m c
  | .rawtext => rawtextH m c
  | .plaintext => plaintextH m c
  | .tagOpen => tagOpenH m c
  | .endTagOpen => endTagOpenH m c
  | .tagName => tagNameH m c
  | .rcdataLt => rcdataLtH m c
  | .rcdataEndOpen => rcdataEndOpenH m c
  | .rcdataEndName => rcdataEndNameH m c
  | .rawtextLt => rawtextLtH m c
  | .rawtextEndOpen => rawtextEndOpenH m c
  | .rawtextEndName => rawtextEndNameH m c
  | .beforeAttrName => beforeAttrNameH m c
  | .attrName => attrNameH m c
  | .afterAttrName => afterAttrNameH m c
  | .beforeAttrValue => beforeAttrValueH m c
  | .attrValueDq => attrValueDqH m c
  | .attrValueSq => attrValueSqH m c
  | .attrValueUnq => attrValueUnqH m c
  | .afterAttrValueQuoted => afterAttrValueQuotedH m c
  | .selfClosingStartTag => selfClosingH m c
  | .bogusComment => bogusCommentH m c
  | .markupDeclOpen => markupDeclOpenH m c
  | .commentStart => commentStartH m c
  | .commentStartDash => commentStartDashH m c
  | .comment => commentH m c
  | .commentLt => commentLtH m c
  | .commentLtBang => commentLtBangH m c
  | .commentLtBangDash => commentLtBangDashH m c
  | .commentLtBangDashDash => commentLtBangDashDashH m c
  | .commentEndDash => commentEndDashH m c
  | .commentEnd => commentEndH m c
  | .commentEndBang => commentEndBangH m c
  | .doctype => doctypeH m c
  | .beforeDoctypeName => beforeDoctypeNameH m c
  | .doctypeName => doctypeNameH m c
  | .afterDoctypeName => afterDoctypeNameH m c
  | .afterDoctypeNameKw => doctypeKwH m c
  | .afterDoctypePublicKw => afterDoctypePublicKwH m c
  | .beforeDoctypePublicId => beforeDoctypePublicIdH m c
  | .doctypePublicIdDq => doctypePublicIdQH '"' m c
  | .doctypePublicIdSq => doctypePublicIdQH '\'' m c
  | .afterDoctypePublicId => afterDoctypePublicIdH m c
  | .betweenDoctypeIds => betweenDoctypeIdsH m c
  | .afterDoctypeSystemKw => afterDoctypeSystemKwH m c
  | .beforeDoctypeSystemId => beforeDoctypeSystemIdH m c
  | .doctypeSystemIdDq => doctypeSystemIdQH '"' m c
  | .doctypeSystemIdSq => doctypeSystemIdQH '\'' m c
  | .afterDoctypeSystemId => afterDoctypeSystemIdH m c
  | .bogusDoctype => bogusDoctypeH m c
  | .piOpen => piOpenH m c
  | .piTarget => piTargetH m c
  | .afterPiTarget => afterPiTargetH m c
  | .piData => piDataH m c
  | .piQuestionable => piQuestionableH m c
  | .charRef => charRefH m c
  | .namedCharRef => namedCharRefH m c
  | .ambiguousAmp => ambiguousAmpH m c
  | .numericCharRef => numericCharRefH m c
  | .hexCharRefStart => hexCharRefStartH m c
  | .hexCharRef => hexCharRefH m c
  | .decCharRef => decCharRefH m c

/-- End of file in the return state of a character reference. -/
def eofRet (m : M) : M := if inAttr m.ret then m.err "eof-in-tag" else m

def eofDoctype (m : M) : M := (m.err "eof-in-doctype").quirks.emitDoctype

/-- The EOF entry of every implemented state. -/
def eof (m : M) : M :=
  match m.st with
  | .data | .rcdata | .rawtext | .plaintext => m
  | .tagOpen => (m.err "eof-before-tag-name").chr '<'
  | .endTagOpen => ((m.err "eof-before-tag-name").chr '<').chr '/'
  | .tagName | .beforeAttrName | .attrName | .afterAttrName | .beforeAttrValue | .attrValueDq
  | .attrValueSq | .attrValueUnq | .afterAttrValueQuoted | .selfClosingStartTag => m.err "eof-in-tag"
  | .rcdataLt | .rawtextLt => m.chr '<'
  | .rcdataEndOpen | .rawtextEndOpen => (m.chr '<').chr '/'
  | .rcdataEndName | .rawtextEndName => ((m.chr '<').chr '/').chrs m.tmp.toList
  | .bogusComment => m.emitComment
  | .markupDeclOpen => { (m.err "incorrectly-opened-comment") with cmt := String.ofList m.kw }.emitComment
  | .commentStart | .commentStartDash | .comment | .commentLt | .commentLtBang | .commentLtBangDash
  | .commentLtBangDashDash | .commentEndDash | .commentEnd | .commentEndBang =>
    (m.err "eof-in-comment").emitComment
  | .doctype | .beforeDoctypeName => (m.err "eof-in-doctype").newDoctype.quirks.emitDoctype
  | .doctypeName | .afterDoctypeName | .afterDoctypePublicKw | .beforeDoctypePublicId
  | .doctypePublicIdDq | .doctypePublicIdSq | .afterDoctypePublicId | .betweenDoctypeIds
  | .afterDoctypeSystemKw | .beforeDoctypeSystemId | .doctypeSystemIdDq | .doctypeSystemIdSq
  | .afterDoctypeSystemId => eofDoctype m
  | .afterDoctypeNameKw => (m.err "invalid-character-sequence-after-doctype-name").quirks.emitDoctype
  | .bogusDoctype => m.emitDoctype
  | .piOpen | .piTarget | .afterPiTarget | .piData | .piQuestionable =>
    m.err "eof-in-processing-instruction"
  | .charRef => eofRet (flushRef m m.tmp.toList)
  | .namedCharRef => eofRet (resolveNamed m none)
  | .ambiguousAmp => eofRet m
  | .numericCharRef | .hexCharRefStart =>
    eofRet (flushRef (m.err "absence-of-digits-in-numeric-character-reference") m.tmp.toList)
  | .hexCharRef | .decCharRef => eofRet (numEnd (m.err "missing-semicolon-after-character-reference"))

/-- Input-stream parse errors (§13.2.3.5): controls (other than ASCII whitespace and NUL) and
noncharacters are reported but passed through unchanged. -/
def inputCheck (m : M) (c : Char) : M :=
  let n := c.toNat
  if isNoncharNat n then m.err "noncharacter-in-input-stream"
  else if isControlNat n && !isAsciiWsNat n && n != 0 then m.err "control-character-in-input-stream"
  else m

/-- Look-ahead states: the spec peeks at the character here without consuming it, so on a
mismatch the state's own parse error comes first and the input-stream error is reported when the
character is actually consumed (by the state it is reconsumed in). html5lib orders errors by
position: the look-ahead error sits at the first peeked character, so the order flips only for
the second and later peeked characters (`kw` non-empty). -/
def isPeek (m : M) : Bool := (m.st == .markupDeclOpen || m.st == .afterDoctypeNameKw) && m.kw ≠ []

/-- One input character: input-stream check plus one state step. -/
def feed (m : M) (c : Char) : M :=
  if isPeek m then inputCheck (step m c) c else step (inputCheck m c) c

/-- The main loop: structural recursion on the input. -/
def run : M → List Char → M
  | m, [] => eof m
  | m, c :: cs => run (feed m c) cs

/-- Input stream preprocessing: CR LF → LF, lone CR → LF (§13.2.3.5). Tail-recursive with a
reversed accumulator so very long inputs do not grow the stack. -/
def normAcc : List Char → List Char → List Char
  | '\r' :: '\n' :: cs, acc => normAcc cs ('\n' :: acc)
  | '\r' :: cs, acc => normAcc cs ('\n' :: acc)
  | c :: cs, acc => normAcc cs (c :: acc)
  | [], acc => acc.reverse

def normNL (cs : List Char) : List Char := normAcc cs []

/-! ## Output: coalesce character actions into character tokens -/

def pend (p : List Char) : List Tok := if p = [] then [] else [.chars (String.ofList p)]

/-- Specification: turn actions (oldest first) into tokens; `p` is pending character data (in\norder). The tokenizer runs `buildAcc`, proven equal to this (`buildAcc_eq`). -/
def build : List Act → List Char → List Tok
  | [], p => pend p
  | .ch c :: as, p => build as (p ++ [c])
  | .tok t :: as, p => pend p ++ (.item t :: build as [])
  | .err _ :: as, p => build as p

/-- The executable form of `build`: tail-recursive, pending characters and output kept reversed
(linear time; `build` itself is the specification, see `buildAcc_eq` in Theorems.lean). -/
def flushR (rp : List Char) (out : List Tok) : List Tok :=
  if rp = [] then out else .chars (String.ofList rp.reverse) :: out

def buildAcc : List Act → List Char → List Tok → List Tok
  | [], rp, out => (flushR rp out).reverse
  | .ch c :: as, rp, out => buildAcc as (c :: rp) out
  | .tok t :: as, rp, out => buildAcc as [] (.item t :: flushR rp out)
  | .err _ :: as, rp, out => buildAcc as rp out

def errorsOf (acts : List Act) : List String :=
  acts.filterMap (fun | .err e => some e | _ => none)

/-- Initial states a caller may request (the html5lib test vocabulary). -/
inductive Init where
  | data | plaintext | rcdata | rawtext | scriptData | cdataSection
  deriving Repr, DecidableEq

inductive Unsupported where
  | unsupportedInitialState (name : String)
  deriving Repr, DecidableEq

structure Result where
  tokens : List Tok
  errors : List String
  deriving Repr

def initSt : Init → Except Unsupported St
  | .data => .ok .data
  | .plaintext => .ok .plaintext
  | .rcdata => .ok .rcdata
  | .rawtext => .ok .rawtext
  | .scriptData => .error (.unsupportedInitialState "Script data state")
  | .cdataSection => .error (.unsupportedInitialState "CDATA section state")

/-- Tokenize a list of characters from a given initial state with an optional last start tag
name. Total: every input gives a result; out-of-subset initial states give `.error`. -/
def tokenizeList (init : Init) (lastStart : Option String) (input : List Char) :
    Except Unsupported Result :=
  match initSt init with
  | .error e => .error e
  | .ok s =>
    let m := run { st := s, lastStart := lastStart } (normNL input)
    let acts := m.acts.reverse
    .ok { tokens := buildAcc acts [] [], errors := errorsOf acts }

def tokenize (init : Init) (lastStart : Option String) (input : String) : Except Unsupported Result :=
  tokenizeList init lastStart input.toList

end Html
