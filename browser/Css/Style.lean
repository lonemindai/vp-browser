import Css.Parser

/-!
# VP-B2: computed style for the implemented property subset, and the cascade

Supported properties (REPORT §Subset): display (block | inline | none; list-item, table*,
flex, grid, inline-block etc. are reported UNSUPPORTED), width, height, margin(-*) incl. auto,
padding(-*), border(-*)(-width|-style|-color) with styles none | hidden | solid, background-color
and `background` (a single color), color, font-size, font-family (accepted, ignored: every glyph
is an Ahem-style em square). Anything else is reported as UNSUPPORTED (property name), never
a crash.
-/

namespace Css

inductive Len where
  | auto
  | px (n : Nat)
  /-- percentage `m · 10^-sc` -/
  | pct (m : Nat) (sc : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Resolve a length against a reference size (the containing block width). `auto` → `dflt`. -/
def Len.res (l : Len) (ref dflt : Nat) : Nat :=
  match l with
  | .auto => dflt
  | .px n => n
  | .pct m sc => (ref * m + 50 * 10 ^ sc) / (100 * 10 ^ sc)

inductive Disp where
  | block | inline | none
  deriving Repr, DecidableEq, Inhabited

inductive BS where
  | none | solid
  deriving Repr, DecidableEq, Inhabited

structure Side where
  w : Nat := 3
  s : BS := .none
  /-- `none` = currentColor -/
  c : Option Nat := none
  deriving Repr, Inhabited

/-- Used border width: 0 when the style is none/hidden (CSS B&B 3 §4.3). -/
def Side.used (s : Side) : Nat := if s.s == .solid then s.w else 0

/-- line-height: `normal`, a number `m·10^-sc` (inherited as a number), or px. -/
inductive LH where
  | normal
  | num (m sc : Nat)
  | px (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- white-space (CSS 2.2 §16.6). -/
inductive WS where
  | normal | pre | nowrap | preWrap | preLine
  deriving Repr, DecidableEq, Inhabited

inductive TA where
  | left | right | center
  deriving Repr, DecidableEq, Inhabited

inductive TT where
  | none | upper | lower | cap
  deriving Repr, DecidableEq, Inhabited

structure Sty where
  disp : Disp := .inline
  w : Len := .auto
  h : Len := .auto
  mt : Len := .px 0
  mr : Len := .px 0
  mb : Len := .px 0
  ml : Len := .px 0
  pt : Len := .px 0
  pr : Len := .px 0
  pb : Len := .px 0
  pl : Len := .px 0
  bt : Side := {}
  br : Side := {}
  bb : Side := {}
  bl : Side := {}
  bg : Option Nat := none
  color : Nat := 0
  fs : Nat := 16
  /-- B3 text properties (all inherited) -/
  ahem : Bool := false
  lh : LH := .normal
  ws : WS := .normal
  ls : Nat := 0
  wsp : Nat := 0
  ti : Len := .px 0
  ta : TA := .left
  tt : TT := .none
  deriving Repr, Inhabited

/-- Used line height in px (`normal` = the content area = 1 em for both faces). -/
def Sty.lhPx (s : Sty) : Nat :=
  match s.lh with
  | .normal => s.fs
  | .num m sc => (2 * s.fs * m + 10 ^ sc) / (2 * 10 ^ sc)
  | .px n => n

/-! ## Value parsing -/

def nonWs (v : List Tok) : List Tok := v.filter (· != .ws)

def pow10 (n : Nat) : Nat := 10 ^ n

def roundDiv (a b : Nat) : Nat := if b = 0 then 0 else (2 * a + b) / (2 * b)

/-- Unit factor as a fraction (numerator, denominator) of CSS px; `none` = unsupported unit. -/
def unitFactor (u : String) (fs : Nat) : Option (Nat × Nat) :=
  match lower u with
  | "px" => some (1, 1) | "pt" => some (4, 3) | "pc" => some (16, 1) | "in" => some (96, 1)
  | "cm" => some (9600, 254) | "mm" => some (9600, 2540) | "q" => some (9600, 10160)
  | "em" => some (fs, 1) | "rem" => some (16, 1) | "ex" => some (fs * 4, 5) | "ch" => some (fs, 1)
  | _ => none

inductive VErr where
  /-- invalid per CSS: the declaration is ignored -/
  | invalid
  /-- possibly valid, outside the subset -/
  | unsupported (why : String)
  deriving Repr, Inhabited

def lenTok (fs : Nat) (allowPct : Bool) : Tok → Except VErr Len
  | .num m _ _ => if m == 0 then .ok (.px 0) else .error .invalid
  | .dim m sc u =>
    if m < 0 then .error (.unsupported "negative length")
    else match unitFactor u fs with
      | some (a, b) => .ok (.px (roundDiv (m.toNat * a) (pow10 sc * b)))
      | none => .error (.unsupported ("unit " ++ u))
  | .pct m sc =>
    if !allowPct then .error (.unsupported "percentage")
    else if m < 0 then .error (.unsupported "negative percentage") else .ok (.pct m.toNat sc)
  | .ident i => if lower i == "auto" then .ok .auto else .error (.unsupported ("keyword " ++ i))
  | _ => .error .invalid

def namedColor (n : String) : Option (Option Nat) :=
  match lower n with
  | "transparent" => some none
  | "black" => some (some 0x000000) | "silver" => some (some 0xc0c0c0) | "gray" => some (some 0x808080)
  | "grey" => some (some 0x808080) | "white" => some (some 0xffffff) | "maroon" => some (some 0x800000)
  | "red" => some (some 0xff0000) | "purple" => some (some 0x800080) | "fuchsia" => some (some 0xff00ff)
  | "magenta" => some (some 0xff00ff)
  | "green" => some (some 0x008000) | "lime" => some (some 0x00ff00) | "olive" => some (some 0x808000)
  | "yellow" => some (some 0xffff00) | "navy" => some (some 0x000080) | "blue" => some (some 0x0000ff)
  | "teal" => some (some 0x008080) | "aqua" => some (some 0x00ffff) | "cyan" => some (some 0x00ffff)
  | "orange" => some (some 0xffa500)
  | _ => none

def hexColor (s : String) : Option Nat :=
  let cs := s.toList
  if !cs.all isHex then none
  else match cs with
    | [r, g, b] => some ((hexVal r * 17) * 65536 + (hexVal g * 17) * 256 + hexVal b * 17)
    | [r, g, b, a] => if hexVal a == 15 then some ((hexVal r * 17) * 65536 + (hexVal g * 17) * 256 + hexVal b * 17) else none
    | [r1, r2, g1, g2, b1, b2] =>
      some ((hexVal r1 * 16 + hexVal r2) * 65536 + (hexVal g1 * 16 + hexVal g2) * 256 + hexVal b1 * 16 + hexVal b2)
    | [r1, r2, g1, g2, b1, b2, a1, a2] =>
      if hexVal a1 == 15 && hexVal a2 == 15 then
        some ((hexVal r1 * 16 + hexVal r2) * 65536 + (hexVal g1 * 16 + hexVal g2) * 256 + hexVal b1 * 16 + hexVal b2)
      else none
    | _ => none

def chan : Tok → Option Nat
  | .num m sc _ => if m < 0 then some 0 else some (min 255 (roundDiv m.toNat (pow10 sc)))
  | .pct m sc => if m < 0 then some 0 else some (min 255 (roundDiv (m.toNat * 255) (100 * pow10 sc)))
  | _ => none

/-- Color value: `ok none` = transparent, `ok (some c)` = opaque color; currentColor handled by
callers via `colorOrCurrent`. -/
def colorOf : List Tok → Except VErr (Option Nat)
  | [.ident n] => match namedColor n with
    | some c => .ok c
    | none => .error (.unsupported ("color " ++ n))
  | [.hash h _] => match hexColor h with
    | some c => .ok (some c)
    | none => .error (.unsupported ("color #" ++ h))
  | .func f :: args =>
    let f := lower f
    let a := (args.filter (· != .comma))
    if f == "rgb" || f == "rgba" then
      match a with
      | [r, g, b, .rparen] => match chan r, chan g, chan b with
        | some r, some g, some b => .ok (some (r * 65536 + g * 256 + b))
        | _, _, _ => .error .invalid
      | [r, g, b, al, .rparen] => match chan r, chan g, chan b, al with
        | some r, some g, some b, .num 1 0 _ => .ok (some (r * 65536 + g * 256 + b))
        | some _, some _, some _, .num 0 _ _ => .ok none
        | _, _, _, _ => .error (.unsupported "rgba alpha")
      | _ => .error (.unsupported "rgb syntax")
    else .error (.unsupported ("color function " ++ f))
  | _ => .error (.unsupported "color syntax")

def isCurrent (v : List Tok) : Bool :=
  match v with | [.ident n] => lower n == "currentcolor" | _ => false

def bwTok (fs : Nat) : Tok → Except VErr Nat
  | .ident i => match lower i with
    | "thin" => .ok 1 | "medium" => .ok 3 | "thick" => .ok 5
    | _ => .error .invalid
  | t => match lenTok fs false t with
    | .ok (.px n) => .ok n
    | .ok _ => .error .invalid
    | .error (.unsupported "negative length") => .error .invalid
    | .error e => .error e

def bsTok : Tok → Except VErr BS
  | .ident i => match lower i with
    | "none" | "hidden" => .ok .none
    | "solid" => .ok .solid
    | "dotted" | "dashed" | "double" | "groove" | "ridge" | "inset" | "outset" =>
      .error (.unsupported ("border-style " ++ lower i))
    | _ => .error .invalid
  | _ => .error .invalid

/-- 1–4 value box shorthand expansion (top, right, bottom, left). -/
def four {α} : List α → Option (α × α × α × α)
  | [a] => some (a, a, a, a)
  | [a, b] => some (a, b, a, b)
  | [a, b, c] => some (a, b, c, b)
  | [a, b, c, d] => some (a, b, c, d)
  | _ => none

def mapE {α β} (f : α → Except VErr β) : List α → Except VErr (List β)
  | [] => .ok []
  | a :: as => match f a, mapE f as with
    | .ok b, .ok bs => .ok (b :: bs)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Parse a `border` / `border-side` shorthand value: any order of width, style, color. -/
def borderShort (fs : Nat) (v : List Tok) : Except VErr Side :=
  let rec go : Nat → List Tok → Side → Bool → Bool → Bool → Except VErr Side
    | 0, _, _, _, _, _ => .error .invalid
    | _+1, [], s, _, _, _ => .ok s
    | f+1, t :: ts, s, gw, gs, gc =>
      match (if gw then .error .invalid else bwTok fs t : Except VErr Nat) with
      | .ok w => go f ts { s with w := w } true gs gc
      | _ => match (if gs then .error .invalid else bsTok t : Except VErr BS) with
        | .ok st => go f ts { s with s := st } gw true gc
        | .error (.unsupported why) => .error (.unsupported why)
        | _ =>
          if gc then .error .invalid
          else if isCurrent [t] then go f ts { s with c := none } gw gs true
          else
            -- colours may be functions spanning several tokens: take up to the matching ')'
            match t with
            | .func _ =>
              let (inside, rest) := takeTop (fun _ => false) ts [.rparen] []
              let rest' := rest
              match colorOf (t :: inside ++ [.rparen]) with
              | .ok (some c) => go f (rest'.drop 1) { s with c := some c } gw gs true
              | .ok none => .error (.unsupported "transparent border")
              | .error e => .error e
            | _ => match colorOf [t] with
              | .ok (some c) => go f ts { s with c := some c } gw gs true
              | .ok none => .error (.unsupported "transparent border")
              | .error e => .error e
  go (v.length + 1) (nonWs v) { w := 3, s := .none, c := none } false false false

/-- Split a value list into whitespace-separated components, keeping functions whole. -/
def components (v : List Tok) : List (List Tok) :=
  let rec go : Nat → List Tok → List (List Tok) → List (List Tok)
    | 0, _, acc => acc.reverse
    | _+1, [], acc => acc.reverse
    | f+1, .ws :: r, acc => go f r acc
    | f+1, t :: r, acc =>
      match t with
      | .func _ =>
        let (inside, rest) := takeTop (fun _ => false) r [.rparen] []
        go f (rest.drop 1) ((t :: inside ++ [.rparen]) :: acc)
      | _ => go f r ([t] :: acc)
  go (v.length + 1) v []

def colorE (v : List Tok) : Except VErr (Option Nat) := colorOf (nonWs v)

/-! ## Applying one declaration -/


/-- Line height the engine can honour: `normal`, the number 1, or a length equal to the font
size (Ahem's normal line height is 1 em, which is what the line boxes use). -/
def lhOk (fs : Nat) : List Tok → Bool
  | [.ident i] => lower i == "normal" || lower i == "inherit" || lower i == "initial"
  | [.num m sc _] => m == Int.ofNat (10 ^ sc)
  | [.pct m sc] => m == Int.ofNat (100 * 10 ^ sc)
  | [t] => match lenTok fs false t with | .ok (.px n) => n == fs | _ => false
  | _ => false

/-- `font` shorthand: (size token, line-height tokens after `/`). The size is the first
dimension/percentage/size keyword. -/
def fontParts : List Tok → Option Tok × Option (List Tok)
  | [] => (none, none)
  | t :: r =>
    let isSize := match t with
      | .dim _ _ _ | .pct _ _ => true
      | .ident i => ["medium", "small", "large", "x-small", "x-large", "xx-large"].contains (lower i)
      | _ => false
    if isSize then
      match r with
      | .delim '/' :: l :: _ => (some t, some [l])
      | _ => (some t, none)
    else fontParts r

/-- Font family list → `some true` for Ahem, `some false` for a family drawn with Unifont
(a generic family, or the end of the list: every other family is unavailable and the
fallback is Unifont), `none` if the value is not a family list. The first available family
wins: Ahem or a generic family. -/
def familyAhem (v : List Tok) : Option Bool :=
  let names : List String := (components v).filterMap fun c =>
    match nonWs c with
    | [.str x] => some (lower x)
    | is => if is.isEmpty then none else some (" ".intercalate (is.filterMap fun
        | .ident i => some (lower i) | _ => none))
  let generic := ["serif", "sans-serif", "monospace", "cursive", "fantasy", "system-ui",
    "ui-serif", "ui-sans-serif", "ui-monospace", "math", "emoji", "fangsong"]
  if names.isEmpty then none
  else if names == ["inherit"] || names == ["initial"] || names == ["unset"] || names == ["revert"] then none
  else
    let pick := names.find? (fun n => n == "ahem" || generic.contains n)
    some (pick == some "ahem")

/-- `font` shorthand: (tokens before the size, size, line-height token, family tokens). -/
def fontSplit : List Tok → List Tok → List Tok × Option Tok × Option Tok × List Tok
  | [], pre => (pre.reverse, none, none, [])
  | t :: r, pre =>
    let isSize := match t with
      | .dim _ _ _ | .pct _ _ => true
      | .num 0 _ _ => true
      | .ident i => ["medium", "small", "large", "x-small", "x-large", "xx-large", "xx-small",
          "smaller", "larger"].contains (lower i)
      | _ => false
    if isSize then
      match r with
      | .delim '/' :: l :: fam => (pre.reverse, some t, some l, fam)
      | fam => (pre.reverse, some t, none, fam)
    else fontSplit r (t :: pre)

/-- line-height value. Negative values are invalid. -/
def lhOf (fs : Nat) : List Tok → Except VErr LH
  | [.ident i] => if lower i == "normal" then .ok .normal else .error .invalid
  | [.num m sc _] => if m < 0 then .error .invalid else .ok (.num m.toNat sc)
  | [.pct m sc] => if m < 0 then .error .invalid
      else .ok (.px ((2 * fs * m.toNat + 100 * 10 ^ sc) / (200 * 10 ^ sc)))
  | [t] => match lenTok fs false t with
    | .ok (.px n) => .ok (.px n)
    | .ok _ => .error .invalid
    | .error e => .error e
  | _ => .error .invalid

/-- letter-spacing / word-spacing: `normal` = 0, a non-negative length. -/
def spacingOf (fs : Nat) : List Tok → Except VErr Nat
  | [.ident i] => if lower i == "normal" then .ok 0 else .error .invalid
  | [t] => match lenTok fs false t with
    | .ok (.px n) => .ok n
    | .ok _ => .error .invalid
    | .error e => .error e
  | _ => .error (.unsupported "value syntax")

/-- `ch` and `ex` follow the face: Ahem 1 em / 0.8 em (what `unitFactor` assumes), GNU Unifont
0.5 em / 0.5 em (advance of '0' = 8 of 16 px; x-height of 'x' = 8 of 16 rows). For Unifont the
dimension is rewritten to the equal `em` value. -/
def chFix (ahem : Bool) (v : List Tok) : List Tok :=
  if ahem then v else v.map fun
    | .dim m sc u => if lower u == "ch" || lower u == "ex" then .dim (m * 5) (sc + 1) "em" else .dim m sc u
    | t => t

/-- Result of one declaration: new style, or a note (unsupported property/value). Invalid
declarations are ignored silently, as CSS requires. -/
def applyDecl (parent : Sty) (s : Sty) (d0 : Decl) : Sty × Option String :=
  let d := { d0 with value := chFix s.ahem d0.value }
  let fs := s.fs
  let v := nonWs d.value
  let unsup (why : String) : Sty × Option String := (s, some (d.name ++ ": " ++ why))
  let lenP (allowPct : Bool) (k : Len → Sty) (noAuto : Bool) : Sty × Option String :=
    match v with
    | [t] => match lenTok fs allowPct t with
      | .ok .auto => if noAuto then (s, none) else (k .auto, none)
      | .ok l => (k l, none)
      | .error .invalid => (s, none)
      | .error (.unsupported w) => unsup w
    | _ => unsup "value syntax"
  let padP (k : Len → Sty) : Sty × Option String :=
    match v with
    | [t] => match lenTok fs true t with
      | .ok .auto => (s, none)
      | .ok l => (k l, none)
      | .error .invalid => (s, none)
      | .error (.unsupported "negative length") => (s, none)
      | .error (.unsupported "negative percentage") => (s, none)
      | .error (.unsupported w) => unsup w
    | _ => unsup "value syntax"
  let sideP (get : Sty → Side) (set : Sty → Side → Sty) (what : String) : Sty × Option String :=
    match what with
    | "width" => match v with
      | [t] => match bwTok fs t with
        | .ok w => (set s { get s with w := w }, none)
        | .error .invalid => (s, none)
        | .error (.unsupported w) => unsup w
      | _ => unsup "value syntax"
    | "style" => match v with
      | [t] => match bsTok t with
        | .ok b => (set s { get s with s := b }, none)
        | .error .invalid => (s, none)
        | .error (.unsupported w) => unsup w
      | _ => unsup "value syntax"
    | _ => -- color
      if isCurrent v then (set s { get s with c := none }, none)
      else match colorE v with
        | .ok (some c) => (set s { get s with c := some c }, none)
        | .ok none => unsup "transparent border"
        | .error .invalid => (s, none)
        | .error (.unsupported w) => unsup w
  let allSides (f : Side → Side) : Sty :=
    { s with bt := f s.bt, br := f s.br, bb := f s.bb, bl := f s.bl }
  let isKw (k : String) : Bool := match v with | [.ident i] => lower i == k | _ => false
  if isKw "inherit" || isKw "initial" || isKw "unset" || isKw "revert" then
    match d.name with
    | "color" => (if isKw "initial" then { s with color := 0 } else { s with color := parent.color }, none)
    | "font-family" => ({ s with ahem := if isKw "initial" then false else parent.ahem }, none)
    | "line-height" => ({ s with lh := if isKw "initial" then .normal else parent.lh }, none)
    | "white-space" => ({ s with ws := if isKw "initial" then .normal else parent.ws }, none)
    | "letter-spacing" => ({ s with ls := if isKw "initial" then 0 else parent.ls }, none)
    | "word-spacing" => ({ s with wsp := if isKw "initial" then 0 else parent.wsp }, none)
    | "text-indent" => ({ s with ti := if isKw "initial" then .px 0 else parent.ti }, none)
    | "text-align" => ({ s with ta := if isKw "initial" then .left else parent.ta }, none)
    | "text-transform" => ({ s with tt := if isKw "initial" then .none else parent.tt }, none)
    | "font-size" => (s, none)
    | _ => unsup "css-wide keyword"
  else
  match d.name with
  | "display" => match v with
    | [.ident i] => match lower i with
      | "block" => ({ s with disp := .block }, none)
      | "inline" => ({ s with disp := .inline }, none)
      | "none" => ({ s with disp := .none }, none)
      | o => unsup o
    | _ => unsup "value syntax"
  | "width" => lenP true (fun l => { s with w := l }) false
  | "height" => match v with
    | [.pct _ _] => ({ s with h := .auto }, some "height: percentage (treated as auto)")
    | _ => lenP false (fun l => { s with h := l }) false
  | "margin-top" => lenP true (fun l => { s with mt := l }) false
  | "margin-right" => lenP true (fun l => { s with mr := l }) false
  | "margin-bottom" => lenP true (fun l => { s with mb := l }) false
  | "margin-left" => lenP true (fun l => { s with ml := l }) false
  | "padding-top" => padP (fun l => { s with pt := l })
  | "padding-right" => padP (fun l => { s with pr := l })
  | "padding-bottom" => padP (fun l => { s with pb := l })
  | "padding-left" => padP (fun l => { s with pl := l })
  | "margin" => match mapE (lenTok fs true) v with
    | .ok ls => match four ls with
      | some (a, b, c, e) => ({ s with mt := a, mr := b, mb := c, ml := e }, none)
      | none => (s, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "padding" => match mapE (lenTok fs true) v with
    | .ok ls =>
      if ls.contains .auto then (s, none)
      else match four ls with
        | some (a, b, c, e) => ({ s with pt := a, pr := b, pb := c, pl := e }, none)
        | none => (s, none)
    | .error .invalid => (s, none)
    | .error (.unsupported "negative length") => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-top-width" => sideP (·.bt) (fun s x => { s with bt := x }) "width"
  | "border-right-width" => sideP (·.br) (fun s x => { s with br := x }) "width"
  | "border-bottom-width" => sideP (·.bb) (fun s x => { s with bb := x }) "width"
  | "border-left-width" => sideP (·.bl) (fun s x => { s with bl := x }) "width"
  | "border-top-style" => sideP (·.bt) (fun s x => { s with bt := x }) "style"
  | "border-right-style" => sideP (·.br) (fun s x => { s with br := x }) "style"
  | "border-bottom-style" => sideP (·.bb) (fun s x => { s with bb := x }) "style"
  | "border-left-style" => sideP (·.bl) (fun s x => { s with bl := x }) "style"
  | "border-top-color" => sideP (·.bt) (fun s x => { s with bt := x }) "color"
  | "border-right-color" => sideP (·.br) (fun s x => { s with br := x }) "color"
  | "border-bottom-color" => sideP (·.bb) (fun s x => { s with bb := x }) "color"
  | "border-left-color" => sideP (·.bl) (fun s x => { s with bl := x }) "color"
  | "border-width" => match mapE (bwTok fs) v with
    | .ok ws => match four ws with
      | some (a, b, c, e) =>
        ({ s with bt := { s.bt with w := a }, br := { s.br with w := b },
                  bb := { s.bb with w := c }, bl := { s.bl with w := e } }, none)
      | none => (s, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-style" => match mapE bsTok v with
    | .ok ws => match four ws with
      | some (a, b, c, e) =>
        ({ s with bt := { s.bt with s := a }, br := { s.br with s := b },
                  bb := { s.bb with s := c }, bl := { s.bl with s := e } }, none)
      | none => (s, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-color" =>
    let cs := components d.value
    match mapE (fun c => if isCurrent c then .ok none else
        match colorOf c with
        | .ok (some x) => .ok (some x)
        | .ok none => .error (.unsupported "transparent border")
        | .error e => .error e) cs with
    | .ok ws => match four ws with
      | some (a, b, c, e) =>
        ({ s with bt := { s.bt with c := a }, br := { s.br with c := b },
                  bb := { s.bb with c := c }, bl := { s.bl with c := e } }, none)
      | none => (s, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border" => match borderShort fs d.value with
    | .ok sd => (allSides (fun _ => sd), none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-top" => match borderShort fs d.value with
    | .ok sd => ({ s with bt := sd }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-right" => match borderShort fs d.value with
    | .ok sd => ({ s with br := sd }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-bottom" => match borderShort fs d.value with
    | .ok sd => ({ s with bb := sd }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "border-left" => match borderShort fs d.value with
    | .ok sd => ({ s with bl := sd }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "background-color" => match colorE d.value with
    | .ok c => ({ s with bg := c }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "background" => match colorE d.value with
    | .ok c => ({ s with bg := c }, none)
    | .error .invalid => unsup "background value"
    | .error (.unsupported w) => unsup w
  | "color" =>
    if isCurrent v then (s, none) else
    match colorE d.value with
    | .ok (some c) => ({ s with color := c }, none)
    | .ok none => unsup "transparent text"
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "font-size" => (s, none)  -- resolved in the first pass (`applyFs`)
  | "font-family" => match familyAhem d.value with
    | some a => ({ s with ahem := a }, none)
    | none => (s, none)
  | "font" =>
    -- shorthand: size (resolved in `applyFs`), `/line-height` and family are honoured; a
    -- style/weight/variant other than `normal` is reported (the faces have one style only)
    let (pre, _, lhT, fam) := fontSplit (nonWs d.value) []
    if pre.any (fun t => match t with | .ident i => lower i != "normal" | _ => true) then
      unsup "style/weight/variant"
    else
    let s := { s with lh := .normal }
    let s := match familyAhem fam with
      | some a => { s with ahem := a }
      | none => { s with ahem := false }
    match lhT with
    | some lt => match lhOf s.fs [lt] with
      | .ok l => ({ s with lh := l }, none)
      | .error .invalid => (s, none)
      | .error (.unsupported w) => unsup w
    | none => (s, none)
  | "line-height" => match lhOf s.fs v with
    | .ok l => ({ s with lh := l }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "white-space" => match v with
    | [.ident i] => match lower i with
      | "normal" => ({ s with ws := .normal }, none)
      | "pre" => ({ s with ws := .pre }, none)
      | "nowrap" => ({ s with ws := .nowrap }, none)
      | "pre-wrap" => ({ s with ws := .preWrap }, none)
      | "pre-line" => ({ s with ws := .preLine }, none)
      | o => unsup o
    | _ => unsup "value syntax"
  | "letter-spacing" => match spacingOf fs v with
    | .ok n => ({ s with ls := n }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "word-spacing" => match spacingOf fs v with
    | .ok n => ({ s with wsp := n }, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => unsup w
  | "text-indent" => match v with
    | [t] => match lenTok fs true t with
      | .ok .auto => (s, none)
      | .ok l => ({ s with ti := l }, none)
      | .error .invalid => (s, none)
      | .error (.unsupported w) => unsup w
    | _ => unsup "value syntax"
  | "text-align" => match v with
    | [.ident i] => match lower i with
      | "left" | "start" => ({ s with ta := .left }, none)
      | "right" | "end" => ({ s with ta := .right }, none)
      | "center" => ({ s with ta := .center }, none)
      | o => unsup o
    | _ => unsup "value syntax"
  | "text-transform" => match v with
    | [.ident i] => match lower i with
      | "none" => ({ s with tt := .none }, none)
      | "uppercase" => ({ s with tt := .upper }, none)
      | "lowercase" => ({ s with tt := .lower }, none)
      | "capitalize" => ({ s with tt := .cap }, none)
      | o => unsup o
    | _ => unsup "value syntax"
  | "text-decoration" | "text-decoration-line" => match v with
    | [.ident i] => if lower i == "none" then (s, none) else unsup (lower i)
    | _ => unsup "value syntax"
  | "direction" => match v with
    | [.ident i] => if lower i == "ltr" then (s, none) else unsup (lower i)
    | _ => unsup "value syntax"
  | "unicode-bidi" => match v with
    | [.ident i] => if lower i == "normal" then (s, none) else unsup (lower i)
    | _ => unsup "value syntax"
  | "font-weight" | "font-style" | "font-variant" => match v with
    | [.ident i] => if lower i == "normal" then (s, none) else unsup (lower i)
    | _ => unsup "value"
  | n =>
    if n.startsWith "-" then (s, none) -- vendor-prefixed: ignored
    else unsup "property"

/-- font-size first pass: em/% resolve against the parent's font size. The `font` shorthand
contributes its size token. -/
def applyFs (parent : Sty) (s0 : Sty) (d : Decl) : Sty × Option String :=
  -- the face is decided in this first pass too, so that `ch`/`ex` lengths see it
  let s := if d.name == "font-family" then
      (match familyAhem d.value with | some a => { s0 with ahem := a } | none => s0)
    else if d.name == "font" then
      (let (_, sz, _, fam) := fontSplit (nonWs d.value) []
       if sz.isSome then (match familyAhem fam with | some a => { s0 with ahem := a } | none => { s0 with ahem := false }) else s0)
    else s0
  if d.name != "font-size" && d.name != "font" then (s, none) else
  let v := if d.name == "font" then (match (fontParts (nonWs d.value)).1 with
    | some t => [t] | none => []) else nonWs d.value
  if d.name == "font" && v.isEmpty then (s, some "font: no size") else
  match v with
  | [.pct m sc] => if m < 0 then (s, none) else ({ s with fs := roundDiv (parent.fs * m.toNat) (100 * pow10 sc) }, none)
  | [.ident i] =>
    match lower i with
    | "medium" => ({ s with fs := 16 }, none)
    | "inherit" => ({ s with fs := parent.fs }, none)
    | "initial" => ({ s with fs := 16 }, none)
    | "small" => ({ s with fs := 13 }, none)
    | "large" => ({ s with fs := 18 }, none)
    | "x-small" => ({ s with fs := 10 }, none)
    | "x-large" => ({ s with fs := 24 }, none)
    | "xx-large" => ({ s with fs := 32 }, none)
    | o => (s, some ("font-size: " ++ o))
  | [t] => match lenTok parent.fs false t with
    | .ok (.px n) => ({ s with fs := n }, none)
    | .ok _ => (s, none)
    | .error .invalid => (s, none)
    | .error (.unsupported w) => (s, some ("font-size: " ++ w))
  | _ => (s, some "font-size: value syntax")

/-! ## The cascade -/

/-- A declaration with its cascade key: (origin/importance rank, specificity, order). -/
structure Cand where
  key : Nat
  d : Decl
  deriving Inhabited

def mkKey (rank spec order : Nat) : Nat := rank * 2 ^ 60 + spec * 2 ^ 24 + order

/-- Initial values plus inheritance of `color` and `font-size`. -/
def inheritFrom (p : Sty) : Sty :=
  { color := p.color, fs := p.fs, ahem := p.ahem, lh := p.lh, ws := p.ws, ls := p.ls,
    wsp := p.wsp, ti := p.ti, ta := p.ta, tt := p.tt }

/-- Compute the style of one element. `sheet` is UA rules (rank 0) then author rules (rank 1);
`inl` is the style attribute's declarations (rank 2). Returns the style and notes. -/
def computeStyle (parent : Sty) (rules : Array (Nat × Rule)) (inl : Array Decl)
    (e : ElInfo) (anc : List ElInfo) : Sty × List String :=
  let fromRules : List Cand := Id.run do
    let mut out : List Cand := []
    let mut order := 0
    for (origin, r) in rules do
      let best := r.sels.foldl (fun acc s =>
        if matchSel s e anc then (match acc with
          | some b => some (max b (specOf s))
          | none => some (specOf s)) else acc) none
      match best with
      | some sp =>
        for d in r.decls do
          order := order + 1  -- per declaration: later declarations win ties (CSS Cascade §6.4.4)
          let rank := if d.important then (if origin == 0 then 5 else 3) else origin
          out := { key := mkKey rank sp order, d := d } :: out
      | none => pure ()
    return out
  let fromInl : List Cand := (inl.toList.zipIdx.map fun (d, i) =>
    { key := mkKey (if d.important then 4 else 2) 0 i, d := d })
  let all := (fromRules ++ fromInl).mergeSort (fun a b => a.key ≤ b.key)
  let base := inheritFrom parent
  let (s1, n1) := all.foldl (fun (acc : Sty × List String) c =>
    let (s, ns) := acc
    let (s', n) := applyFs parent s c.d
    (s', match n with | some x => x :: ns | none => ns)) (base, [])
  let (s2, n2) := all.foldl (fun (acc : Sty × List String) c =>
    let (s, ns) := acc
    let (s', n) := applyDecl parent s c.d
    (s', match n with | some x => x :: ns | none => ns)) (s1, n1)
  (s2, n2.reverse)

/-- The UA style sheet (subset of HTML §15.3). -/
def uaSheet : String :=
  "html, body, div, p, address, article, aside, blockquote, center, dd, dl, dt, figcaption, " ++
  "figure, footer, form, h1, h2, h3, h4, h5, h6, header, hgroup, hr, main, nav, ol, section, " ++
  "ul, pre, legend, fieldset, details, summary, menu, dir, listing, xmp, plaintext { display: block } " ++
  "head, style, script, title, meta, link, base, template, noscript, area, datalist, param, " ++
  "rp, noembed, noframes { display: none } " ++
  "body { margin: 8px } p, dl, blockquote, figure, ul, ol, menu, dir { margin-top: 1em; margin-bottom: 1em } " ++
  "h1 { font-size: 2em; margin-top: 0.67em; margin-bottom: 0.67em } " ++
  "h2 { font-size: 1.5em; margin-top: 0.83em; margin-bottom: 0.83em } " ++
  "h3 { font-size: 1.17em; margin-top: 1em; margin-bottom: 1em } " ++
  "blockquote, figure { margin-left: 40px; margin-right: 40px } " ++
  "ul, ol, menu, dir { padding-left: 40px } dd { margin-left: 40px } " ++
  "pre { white-space: pre; margin-top: 1em; margin-bottom: 1em } " ++
  "hr { border-style: solid; border-width: 1px; margin-top: 0.5em; margin-bottom: 0.5em; color: gray; border-color: gray }"

end Css
