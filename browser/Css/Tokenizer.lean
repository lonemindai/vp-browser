/-!
# VP-B2: CSS tokenizer (CSS Syntax Module Level 3, §4 "Tokenization"), pure Lean 4 core

Source of truth: CSS Syntax Module Level 3, Editor's Draft, §4 (sources/spec/css-syntax-3.html).
Every token type of §4 is produced: ident, function, at-keyword, hash (id/unrestricted), string,
bad-string, url, bad-url, delim, number (integer/number), percentage, dimension, whitespace, CDO,
CDC, colon, semicolon, comma, [ ] ( ) { }. Comments are consumed (§4.3.2).

Numbers are kept exact as `mant * 10^(-scale)` (`Int × Nat`); the exponent is clamped to
±40 (out-of-range exponents give a defined, documented value, see REPORT §Subset).

Totality (bar 2): every consumer is structural on its input or takes a fuel argument that
decreases on each recursive call; the top loop starts with fuel = input length + 1. Every step
is meant to consume at least one code point, so fuel should never be the binding limit; that
progress fact is NOT proven in Lean (REPORT §NOT CLAIMED). If fuel ran out, the remaining input
would be dropped: a defined result, never a crash. No `partial`, no well-founded recursion.
-/

namespace Css

inductive Tok where
  | ws
  | ident (s : String)
  | func (s : String)
  | atKw (s : String)
  | hash (s : String) (isId : Bool)
  | str (s : String)
  | badStr
  | url (s : String)
  | badUrl
  | delim (c : Char)
  | num (m : Int) (sc : Nat) (isInt : Bool)
  | pct (m : Int) (sc : Nat)
  | dim (m : Int) (sc : Nat) (u : String)
  | cdo | cdc | colon | semi | comma | lbrack | rbrack | lparen | rparen | lbrace | rbrace
  deriving Repr, DecidableEq, Inhabited

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isHex (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def hexVal (c : Char) : Nat :=
  if isDigit c then c.toNat - 48 else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87 else c.toNat - 55
def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isNameStart (c : Char) : Bool := isLetter c || c.toNat ≥ 0x80 || c == '_'
def isName (c : Char) : Bool := isNameStart c || isDigit c || c == '-'
def isNonPrintable (c : Char) : Bool :=
  let n := c.toNat; n ≤ 8 || n == 0xB || (0xE ≤ n && n ≤ 0x1F) || n == 0x7F

/-- ASCII lower-casing (CSS keywords are ASCII case-insensitive). -/
def lowerC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def lower (s : String) : String := String.ofList (s.toList.map lowerC)

/-- §3.3 preprocessing: CR LF, CR, FF → LF; NUL → U+FFFD. Tail-recursive. -/
def prepAcc : List Char → List Char → List Char
  | '\r' :: '\n' :: cs, acc => prepAcc cs ('\n' :: acc)
  | '\r' :: cs, acc => prepAcc cs ('\n' :: acc)
  | '\x0C' :: cs, acc => prepAcc cs ('\n' :: acc)
  | '\x00' :: cs, acc => prepAcc cs ('�' :: acc)
  | c :: cs, acc => prepAcc cs (c :: acc)
  | [], acc => acc.reverse

def prep (cs : List Char) : List Char := prepAcc cs []

/-- §4.3.8: the input starts with a valid escape. -/
def validEsc : List Char → Bool
  | '\\' :: '\n' :: _ => false
  | '\\' :: _ => true
  | _ => false

/-- §4.3.9: the input would start an ident sequence. -/
def startsIdent : List Char → Bool
  | '-' :: c :: rest => isNameStart c || c == '-' || validEsc (c :: rest)
  | ['-'] => false
  | c :: rest => isNameStart c || validEsc (c :: rest)
  | [] => false

/-- §4.3.10: the input would start a number. -/
def startsNumber : List Char → Bool
  | c :: d :: rest =>
    if c == '+' || c == '-' then
      isDigit d || (d == '.' && (match rest with | e :: _ => isDigit e | [] => false))
    else if c == '.' then isDigit d
    else isDigit c
  | [c] => isDigit c
  | [] => false

def hexRun : Nat → List Char → Nat → Nat × List Char
  | 0, cs, v => (v, cs)
  | _+1, [], v => (v, [])
  | k+1, c :: cs, v => if isHex c then hexRun k cs (v * 16 + hexVal c) else (v, c :: cs)

/-- §4.3.7 consume an escaped code point (input is just after the backslash). -/
def consumeEscape : List Char → Char × List Char
  | [] => ('�', [])
  | c :: cs =>
    if isHex c then
      let (v, r) := hexRun 5 cs (hexVal c)
      let r := match r with
        | w :: r' => if isWs w then r' else w :: r'
        | [] => []
      let ch := if v == 0 || (0xD800 ≤ v && v ≤ 0xDFFF) || v > 0x10FFFF then '�' else Char.ofNat v
      (ch, r)
    else (c, cs)

/-- §4.3.11 consume an ident sequence. -/
def consumeName : Nat → List Char → String → String × List Char
  | 0, cs, acc => (acc, cs)
  | _+1, [], acc => (acc, [])
  | f+1, c :: cs, acc =>
    if isName c then consumeName f cs (acc.push c)
    else if validEsc (c :: cs) then
      let (e, r) := consumeEscape cs
      consumeName f r (acc.push e)
    else (acc, c :: cs)

def natOfDigits (ds : List Char) : Nat := ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0

/-- Exponent clamp (documented): |exponent| ≤ 40. -/
def expCap : Nat := 40

/-- §4.3.12 consume a number: (mantissa, scale, is-integer), value = mantissa · 10^(-scale). -/
def consumeNumber (cs : List Char) : (Int × Nat × Bool) × List Char :=
  let (neg, cs) : Bool × List Char := match cs with
    | '+' :: r => (false, r)
    | '-' :: r => (true, r)
    | _ => (false, cs)
  let (ip, cs) := cs.span isDigit
  let (fp, isInt, cs) : List Char × Bool × List Char := match cs with
    | '.' :: d :: r =>
      if isDigit d then let (f, r') := (d :: r).span isDigit; (f, false, r') else ([], true, cs)
    | _ => ([], true, cs)
  let (e, isInt, cs) : Int × Bool × List Char := match cs with
    | c :: r =>
      if c == 'e' || c == 'E' then
        match r with
        | s :: d :: r' =>
          if (s == '+' || s == '-') && isDigit d then
            let (ed, r'') := (d :: r').span isDigit
            let v : Int := Int.ofNat (min (natOfDigits ed) expCap)
            (if s == '-' then -v else v, false, r'')
          else if isDigit s then
            let (ed, r'') := (s :: d :: r').span isDigit
            (Int.ofNat (min (natOfDigits ed) expCap), false, r'')
          else (0, isInt, cs)
        | [s] => if isDigit s then (Int.ofNat (natOfDigits [s]), false, []) else (0, isInt, cs)
        | [] => (0, isInt, cs)
      else (0, isInt, cs)
    | [] => (0, isInt, cs)
  let m : Int := Int.ofNat (natOfDigits (ip ++ fp))
  let m := if neg then -m else m
  let sc : Int := Int.ofNat fp.length - e
  if sc < 0 then ((m * (10 : Int) ^ (Int.toNat (-sc)), 0, isInt), cs)
  else ((m, Int.toNat sc, isInt), cs)

/-- §4.3.5 consume a string token (input is just after the opening quote `q`). -/
def consumeString : Nat → Char → List Char → String → Tok × List Char
  | 0, _, cs, acc => (.str acc, cs)
  | _+1, _, [], acc => (.str acc, [])
  | f+1, q, c :: cs, acc =>
    if c == q then (.str acc, cs)
    else if c == '\n' then (.badStr, c :: cs)
    else if c == '\\' then
      match cs with
      | [] => (.str acc, [])
      | '\n' :: r => consumeString f q r acc
      | _ =>
        let (e, r) := consumeEscape cs
        consumeString f q r (acc.push e)
    else consumeString f q cs (acc.push c)

/-- §4.3.14 consume the remnants of a bad url. -/
def badUrlRem : Nat → List Char → List Char
  | 0, cs => cs
  | _+1, [] => []
  | f+1, c :: cs =>
    if c == ')' then cs
    else if validEsc (c :: cs) then badUrlRem f (consumeEscape cs).2
    else badUrlRem f cs

/-- §4.3.6 consume a url token (leading whitespace already dropped). -/
def consumeUrl : Nat → List Char → String → Tok × List Char
  | 0, cs, acc => (.url acc, cs)
  | _+1, [], acc => (.url acc, [])
  | f+1, c :: cs, acc =>
    if c == ')' then (.url acc, cs)
    else if isWs c then
      match cs.dropWhile isWs with
      | [] => (.url acc, [])
      | ')' :: r' => (.url acc, r')
      | r => (.badUrl, badUrlRem f r)
    else if c == '"' || c == '\'' || c == '(' || isNonPrintable c then (.badUrl, badUrlRem f cs)
    else if c == '\\' then
      if validEsc (c :: cs) then
        let (e, r) := consumeEscape cs
        consumeUrl f r (acc.push e)
      else (.badUrl, badUrlRem f cs)
    else consumeUrl f cs (acc.push c)

/-- §4.3.4 consume an ident-like token. -/
def identLike (f : Nat) (cs : List Char) : Tok × List Char :=
  let (name, r) := consumeName f cs ""
  match r with
  | '(' :: r' =>
    if lower name == "url" then
      let r2 := r'.dropWhile isWs
      match r2 with
      | q :: _ =>
        if q == '"' || q == '\'' then
          (.func name, match r' with | w :: _ => if isWs w then ' ' :: r2 else r2 | [] => r2)
        else consumeUrl f r2 ""
      | [] => consumeUrl f r2 ""
    else (.func name, r')
  | _ => (.ident name, r)

/-- §4.3.3 consume a numeric token. -/
def numeric (f : Nat) (cs : List Char) : Tok × List Char :=
  let ((m, sc, isInt), r) := consumeNumber cs
  if startsIdent r then
    let (u, r') := consumeName f r ""
    (.dim m sc u, r')
  else match r with
    | '%' :: r' => (.pct m sc, r')
    | _ => (.num m sc isInt, r)

/-- §4.3.2 consume a comment body (input is just after `/*`). -/
def consumeComment : Nat → List Char → List Char
  | 0, cs => cs
  | _+1, [] => []
  | _+1, '*' :: '/' :: r => r
  | f+1, _ :: r => consumeComment f r

/-- §4.3.1 consume a token whose first code point is `c`. -/
def one (f : Nat) (c : Char) (cs : List Char) : Tok × List Char :=
  if isWs c then (.ws, cs.dropWhile isWs)
  else if c == '"' || c == '\'' then consumeString f c cs ""
  else if c == '#' then
    if (match cs with | d :: _ => isName d | [] => false) || validEsc cs then
      let isId := startsIdent cs
      let (n, r) := consumeName f cs ""
      (.hash n isId, r)
    else (.delim '#', cs)
  else if c == '(' then (.lparen, cs)
  else if c == ')' then (.rparen, cs)
  else if c == '+' then (if startsNumber (c :: cs) then numeric f (c :: cs) else (.delim c, cs))
  else if c == ',' then (.comma, cs)
  else if c == '-' then
    if startsNumber (c :: cs) then numeric f (c :: cs)
    else if (match cs with | '-' :: '>' :: _ => true | _ => false) then (.cdc, cs.drop 2)
    else if startsIdent (c :: cs) then identLike f (c :: cs)
    else (.delim c, cs)
  else if c == '.' then (if startsNumber (c :: cs) then numeric f (c :: cs) else (.delim c, cs))
  else if c == ':' then (.colon, cs)
  else if c == ';' then (.semi, cs)
  else if c == '<' then
    if (match cs with | '!' :: '-' :: '-' :: _ => true | _ => false) then (.cdo, cs.drop 3)
    else (.delim c, cs)
  else if c == '@' then
    if startsIdent cs then let (n, r) := consumeName f cs ""; (.atKw n, r) else (.delim c, cs)
  else if c == '[' then (.lbrack, cs)
  else if c == ']' then (.rbrack, cs)
  else if c == '\\' then (if validEsc (c :: cs) then identLike f (c :: cs) else (.delim c, cs))
  else if c == '{' then (.lbrace, cs)
  else if c == '}' then (.rbrace, cs)
  else if isDigit c then numeric f (c :: cs)
  else if isNameStart c then identLike f (c :: cs)
  else (.delim c, cs)

/-- The tokenizer loop. Fuel `f` decreases on every iteration. -/
def tokLoop : Nat → List Char → Array Tok → Array Tok
  | 0, _, acc => acc
  | _+1, [], acc => acc
  | f+1, '/' :: '*' :: r, acc => tokLoop f (consumeComment f r) acc
  | f+1, c :: cs, acc =>
    let (t, r) := one f c cs
    tokLoop f r (acc.push t)

def tokenizeList (cs : List Char) : Array Tok :=
  let l := prep cs
  tokLoop (l.length + 1) l #[]

def tokenize (s : String) : Array Tok := tokenizeList s.toList

end Css
