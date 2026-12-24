import Css.Tokenizer

/-!
# VP-B2: CSS parsing subset (CSS Syntax 3 §5, Selectors subset)

* Stylesheet: list of qualified rules; at-rules are consumed and dropped (recorded).
* Declarations: `name : value [!important]`, split at top-level `;`.
* Selectors: comma lists of compound selectors (type, `*`, `.class`, `#id`) joined by the
  descendant (whitespace) or child (`>`) combinator. Any other selector syntax makes the whole
  rule invalid (Selectors 4 §3.1 "invalid selector" → rule dropped), recorded as dropped.
All loops are structural on the token list or bounded by a decreasing fuel.
-/

namespace Css

/-- Closing token expected for an opening token. -/
def closer : Tok → Option Tok
  | .lbrace => some .rbrace
  | .lbrack => some .rbrack
  | .lparen => some .rparen
  | .func _ => some .rparen
  | _ => none

/-- Take tokens up to (not including) the first top-level token satisfying `stop`, respecting
nested blocks. Structural on the token list. -/
def takeTop (stop : Tok → Bool) : List Tok → List Tok → List Tok → List Tok × List Tok
  | [], _, acc => (acc.reverse, [])
  | t :: ts, [], acc =>
    if stop t then (acc.reverse, t :: ts)
    else match closer t with
      | some cl => takeTop stop ts [cl] (t :: acc)
      | none => takeTop stop ts [] (t :: acc)
  | t :: ts, s :: ss, acc =>
    if t == s then takeTop stop ts ss (t :: acc)
    else match closer t with
      | some cl => takeTop stop ts (cl :: s :: ss) (t :: acc)
      | none => takeTop stop ts (s :: ss) (t :: acc)

structure Decl where
  name : String
  value : List Tok
  important : Bool
  deriving Repr, Inhabited

def trimWs (ts : List Tok) : List Tok :=
  ((ts.dropWhile (· == .ws)).reverse.dropWhile (· == .ws)).reverse

/-- Strip a trailing `! important` (ASCII case-insensitive). -/
def stripImportant (v : List Tok) : List Tok × Bool :=
  match (trimWs v).reverse with
  | .ident i :: rest =>
    if lower i == "important" then
      match rest.dropWhile (· == .ws) with
      | .delim '!' :: r => (trimWs r.reverse, true)
      | _ => (trimWs v, false)
    else (trimWs v, false)
  | _ => (trimWs v, false)

def mkDecl (name : String) (body : List Tok) : Option Decl :=
  match body.dropWhile (· == .ws) with
  | .colon :: v =>
    let (v, imp) := stripImportant v
    some { name := lower name, value := v, important := imp }
  | _ => none

/-- §5.4.5 consume a list of declarations (block contents). -/
def parseDecls : Nat → List Tok → Array Decl → Array Decl
  | 0, _, acc => acc
  | _+1, [], acc => acc
  | f+1, t :: ts, acc =>
    match t with
    | .ws | .semi => parseDecls f ts acc
    | .ident n =>
      let (body, r) := takeTop (· == .semi) ts [] []
      parseDecls f r (match mkDecl n body with | some d => acc.push d | none => acc)
    | _ =>
      let (_, r) := takeTop (· == .semi) ts [] []
      parseDecls f r acc

def declsOf (ts : List Tok) : Array Decl := parseDecls (ts.length + 1) ts #[]

inductive Simple where
  | type (n : String)
  | univ
  | cls (n : String)
  | id (n : String)
  deriving Repr, DecidableEq, Inhabited

inductive Comb where
  | desc | child
  deriving Repr, DecidableEq, Inhabited

/-- A complex selector, stored right-to-left: the subject compound, then (combinator,
compound) pairs walking toward the root. -/
structure Sel where
  subject : List Simple
  rest : List (Comb × List Simple)
  deriving Repr, Inhabited

/-- Specificity (ids, classes, types) packed as a·2^20 + b·2^10 + c (each count < 1024). -/
def specOf (s : Sel) : Nat :=
  let all := s.subject ++ (s.rest.map (·.2)).foldl (· ++ ·) []
  let a := (all.filter (fun | .id _ => true | _ => false)).length
  let b := (all.filter (fun | .cls _ => true | _ => false)).length
  let c := (all.filter (fun | .type _ => true | _ => false)).length
  (min a 1023) * 1048576 + (min b 1023) * 1024 + min c 1023

def parseCompound : List Tok → List Simple → List Simple × List Tok
  | .ident n :: r, acc => parseCompound r (.type (lower n) :: acc)
  | .delim '*' :: r, acc => parseCompound r (.univ :: acc)
  | .delim '.' :: .ident n :: r, acc => parseCompound r (.cls n :: acc)
  | .hash n true :: r, acc => parseCompound r (.id n :: acc)
  | r, acc => (acc.reverse, r)

/-- Parse one complex selector, left to right; `none` = invalid. Fuel-bounded. -/
def parseSelSeq : Nat → List Tok → List (Comb × List Simple) → Option (List (Comb × List Simple))
  | 0, _, _ => none
  | f+1, ts, acc =>
    let (c, r) := parseCompound ts []
    if c.isEmpty then none
    else
      let acc := acc
      let r1 := r.dropWhile (· == .ws)
      let sawWs := r1.length != r.length
      match r1 with
      | [] => some ((Comb.desc, c) :: acc)
      | .delim '>' :: r2 => parseSelSeq f (r2.dropWhile (· == .ws)) ((Comb.child, c) :: acc)
      | r2 => if sawWs then parseSelSeq f r2 ((Comb.desc, c) :: acc) else none

/-- Convert the left-to-right sequence (stored reversed with the combinator that FOLLOWS each
compound) into right-to-left form. -/
def toSel : List (Comb × List Simple) → Option Sel
  | [] => none
  | (_, subj) :: more =>
    -- `more` is right-to-left already: each entry's combinator is the one between it and the
    -- compound to its right.
    some { subject := subj, rest := more }

def splitCommas (ts : List Tok) : Nat → List (List Tok) → List (List Tok)
  | 0, acc => acc.reverse
  | f+1, acc =>
    let _ := f
    let (a, r) := takeTop (· == .comma) ts [] []
    match r with
    | .comma :: r' => splitCommas r' f (a :: acc)
    | _ => (a :: acc).reverse

def parseSelList (pre : List Tok) : Option (List Sel) :=
  let parts := splitCommas pre (pre.length + 1) []
  parts.foldr (fun p acc =>
    match acc with
    | none => none
    | some l =>
      let p := trimWs p
      match parseSelSeq (p.length + 1) p [] with
      | none => none
      | some seq => match toSel seq with
        | none => none
        | some s => some (s :: l)) (some [])

structure Rule where
  sels : List Sel
  decls : Array Decl
  deriving Inhabited

/-- What the stylesheet parser dropped (for the out-of-subset classification). -/
inductive Dropped where
  | atRule (name : String)
  | badSelector (text : String)
  deriving Repr, Inhabited

def showToks (ts : List Tok) : String :=
  String.intercalate "" (ts.map fun
    | .ws => " " | .ident s => s | .func s => s ++ "(" | .atKw s => "@" ++ s
    | .hash s _ => "#" ++ s | .str s => "\"" ++ s ++ "\"" | .badStr => "<bad-string>"
    | .url s => "url(" ++ s ++ ")" | .badUrl => "<bad-url>" | .delim c => c.toString
    | .num m sc _ => toString m ++ "e-" ++ toString sc | .pct m sc => toString m ++ "e-" ++ toString sc ++ "%"
    | .dim m sc u => toString m ++ "e-" ++ toString sc ++ u
    | .cdo => "<!--" | .cdc => "-->" | .colon => ":" | .semi => ";" | .comma => ","
    | .lbrack => "[" | .rbrack => "]" | .lparen => "(" | .rparen => ")" | .lbrace => "{" | .rbrace => "}")

/-- §5.4.1 consume a list of rules (top level). Fuel = token count + 1. -/
def parseSheet : Nat → List Tok → Array Rule → Array Dropped → Array Rule × Array Dropped
  | 0, _, acc, dr => (acc, dr)
  | _+1, [], acc, dr => (acc, dr)
  | f+1, t :: ts, acc, dr =>
    match t with
    | .ws | .cdo | .cdc => parseSheet f ts acc dr
    | .atKw n =>
      let (_, r) := takeTop (fun t => t == .semi || t == .lbrace) ts [] []
      match r with
      | .semi :: r' => parseSheet f r' acc (dr.push (.atRule n))
      | .lbrace :: r' =>
        let (_, r'') := takeTop (· == .rbrace) r' [] []
        parseSheet f (r''.drop 1) acc (dr.push (.atRule n))
      | _ => (acc, dr.push (.atRule n))
    | _ =>
      let (pre, r) := takeTop (· == .lbrace) (t :: ts) [] []
      match r with
      | .lbrace :: r' =>
        let (body, r'') := takeTop (· == .rbrace) r' [] []
        match parseSelList pre with
        | some sels => parseSheet f (r''.drop 1) (acc.push { sels := sels, decls := declsOf body }) dr
        | none => parseSheet f (r''.drop 1) acc (dr.push (.badSelector (showToks pre)))
      | _ => if (trimWs pre).isEmpty then (acc, dr)
             else (acc, dr.push (.badSelector (showToks pre ++ " (no block)")))

def parseStylesheet (s : String) : Array Rule × Array Dropped :=
  let ts := (tokenize s).toList
  parseSheet (ts.length + 1) ts #[] #[]

/-- Element facts a selector can test. -/
structure ElInfo where
  name : String
  id : Option String
  classes : List String
  deriving Repr, Inhabited

def matchSimple (e : ElInfo) : Simple → Bool
  | .type n => e.name == n
  | .univ => true
  | .cls n => e.classes.contains n
  | .id n => e.id == some n

def matchCompound (e : ElInfo) (c : List Simple) : Bool := c.all (matchSimple e)

def anyTail (p : ElInfo → Bool) (k : List ElInfo → Bool) : List ElInfo → Bool
  | [] => false
  | a :: as => (p a && k as) || anyTail p k as

/-- Match the leftward part of a selector against the ancestor chain (parent first). -/
def matchRest : List (Comb × List Simple) → List ElInfo → Bool
  | [], _ => true
  | (.child, c) :: rest, as =>
    match as with
    | a :: as' => matchCompound a c && matchRest rest as'
    | [] => false
  | (.desc, c) :: rest, as => anyTail (fun a => matchCompound a c) (matchRest rest) as

/-- `rest` entries carry the combinator that sits to the RIGHT of their compound. -/
def matchSel (s : Sel) (e : ElInfo) (anc : List ElInfo) : Bool :=
  matchCompound e s.subject && matchRest s.rest anc

end Css
