import Html.Tokenizer
import Css.Style
import Layout.Core
import Font
import Std.Data.HashSet

/-!
# VP-B2/B3: tree builder over the VP-B1 tokenizer, box generation (B3: text through the bitmap
font faces), painting

* `drive` feeds the B1 tokenizer one character at a time and performs the one piece of tree
  construction feedback the tokenizer needs: after a start tag for a raw-text / RCDATA /
  PLAINTEXT element it switches the tokenizer state (HTML §13.2.6.2 "generic raw text" rules).
* `build` is a small tree builder (not the full HTML tree-construction algorithm, REPORT
  §Subset): open-element stack, void elements, `<p>` auto-close on block start tags, `<li>`
  auto-close, end tags pop to the matching open element (ignored if none is open), implied
  `html`/`body`. In XHTML mode (`.xht`) a self-closing flag closes the element.
* `gen` turns the DOM into boxes (CSS 2.2 §9.2: block boxes, anonymous block boxes around inline
  runs, inline content flattened into atoms) and collects UNSUPPORTED notes.
* `paint` turns the laid-out tree into a display list of filled rectangles.
-/

namespace Dom
open Css Layout

inductive Node where
  | el (name : String) (attrs : List (String × String)) (kids : List Node)
  | text (s : String)
  deriving Inhabited

def rawState (n : String) : Option Html.St :=
  match n with
  | "style" | "script" | "xmp" | "iframe" | "noembed" | "noframes" | "noscript" => some .rawtext
  | "title" | "textarea" => some .rcdata
  | "plaintext" => some .plaintext
  | _ => none

/-- Drive the B1 tokenizer; structural on the input. -/
def drive (xml : Bool) : Html.M → List Char → Html.M
  | m, [] => Html.eof m
  | m, c :: cs =>
    let m' := Html.feed m c
    let m'' :=
      if m.st != .data && m'.st == .data then
        match m'.acts with
        | .tok (.startTag n _ _) :: _ =>
          if xml then m'  -- XML: no raw-text elements; content is parsed (entities decoded)
          else match rawState n with
            | some st => { m' with st := st }
            | none => m'
        | _ => m'
      else m'
    drive xml m'' cs

/-- XML CDATA sections become escaped text (`<` → `&lt;`, `&` → `&amp;`) so that the HTML
tokenizer, which has no CDATA state in its subset, reads their content as character data.
Structural on the input. -/
def cdata : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | ']' :: ']' :: '>' :: r, true, acc => cdata r false acc
  | c :: r, true, acc =>
    if c == '<' then cdata r true ("&lt;".toList.reverse ++ acc)
    else if c == '&' then cdata r true ("&amp;".toList.reverse ++ acc)
    else cdata r true (c :: acc)
  | '<' :: '!' :: '[' :: 'C' :: 'D' :: 'A' :: 'T' :: 'A' :: '[' :: r, false, acc => cdata r true acc
  | c :: r, false, acc => cdata r false (c :: acc)

def tokens (xml : Bool) (src : String) : List Html.Tok :=
  let cs := Html.normNL src.toList
  let cs := if xml then cdata cs false [] else cs
  let m := drive xml {} cs
  Html.buildAcc m.acts.reverse [] []

structure Frame where
  name : String
  attrs : List (String × String)
  kids : List Node
  deriving Inhabited

def voidEls : List String :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track",
   "wbr", "param", "keygen"]

def closesP : List String :=
  ["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl",
   "fieldset", "figcaption", "figure", "footer", "form", "h1", "h2", "h3", "h4", "h5", "h6",
   "header", "hgroup", "hr", "main", "menu", "nav", "ol", "p", "pre", "section", "summary",
   "table", "ul", "listing", "xmp", "plaintext", "li"]

/-- Close the top frame into its parent (the root frame is never closed). -/
def closeTop : List Frame → List Frame
  | f :: p :: rest => { p with kids := Node.el f.name f.attrs f.kids.reverse :: p.kids } :: rest
  | s => s

def popTo (n : String) : Nat → List Frame → List Frame
  | 0, s => s
  | f+1, s =>
    match s with
    | top :: _ :: _ => if top.name == n then closeTop s else popTo n f (closeTop s)
    | _ => s

def inStack (n : String) (s : List Frame) : Bool := (s.dropLast).any (·.name == n)

def addKid (k : Node) : List Frame → List Frame
  | f :: rest => { f with kids := k :: f.kids } :: rest
  | [] => []

def addText (t : String) : List Frame → List Frame
  | f :: rest =>
    match f.kids with
    | .text p :: ks => { f with kids := .text (p ++ t) :: ks } :: rest
    | ks => { f with kids := .text t :: ks } :: rest
  | [] => []

/-- Nesting cap of the tree builder: at most `maxDepth` open elements. A start tag met when the
stack is full is dropped (its content goes to the current element) and leaves a `#depth-limit`
marker, which box generation reports as `UNSUPPORTED nesting deeper than 512 elements`. This
bounds every later recursion over tree depth (styles, boxes, layout, paint). -/
def maxDepth : Nat := 512

def step (xml : Bool) (s : List Frame) : Html.Tok → List Frame
  | .chars d => addText d s
  | .item (.startTag n attrs sc) =>
    let s := if !xml && closesP.contains n && inStack "p" s then popTo "p" s.length s else s
    let s := if !xml && n == "li" && inStack "li" s then popTo "li" s.length s else s
    if voidEls.contains n || (xml && sc) then addKid (.el n attrs []) s
    else if s.length > maxDepth then
      (match s with
       | f :: _ => (match f.kids with
         | .el "#depth-limit" _ _ :: _ => s
         | _ => addKid (.el "#depth-limit" [] []) s)
       | [] => s)
    else { name := n, attrs := attrs, kids := [] } :: s
  | .item (.endTag n) =>
    if inStack n s then popTo n s.length s
    else if n == "br" then addKid (.el "br" [] []) s
    else s
  | _ => s

def closeAll : Nat → List Frame → List Frame
  | 0, s => s
  | f+1, s => match s with
    | _ :: _ :: _ => closeAll f (closeTop s)
    | _ => s

def headish : List String :=
  ["head", "title", "style", "meta", "link", "script", "base", "noscript", "template"]

def isWsText : Node → Bool
  | .text t => t.all (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c')
  | _ => false

def isEl (n : String) : Node → Bool
  | .el m _ _ => m == n
  | _ => false

/-- Parse a document into its `html` element (implied html/body added when missing). -/
def parse (xml : Bool) (src : String) : Node :=
  let toks := tokens xml src
  let s0 : List Frame := [{ name := "#root", attrs := [], kids := [] }]
  let s := toks.foldl (step xml) s0
  let s := closeAll s.length s
  let top := match s with | f :: _ => f.kids.reverse | [] => []
  let (hattrs, hk) := match top.find? (isEl "html") with
    | some (.el _ a k) => (a, k ++ (top.filter (fun n => !isEl "html" n && !isWsText n)))
    | _ => ([], top)
  if hk.any (isEl "body") then .el "html" hattrs hk
  else
    let hd := hk.filter (fun n => match n with | .el m _ _ => headish.contains m | _ => false)
    let rest := hk.filter (fun n => match n with | .el m _ _ => !headish.contains m | _ => true)
    .el "html" hattrs (hd ++ [.el "body" [] rest])

mutual
/-- HTML §13.2.6.4.7: a newline right after a `<pre>`/`<listing>` start tag is dropped.
Structural on the tree. -/
def fixPre : Node → Node
  | .el n a kids =>
    let ks := fixPreL kids
    if n == "pre" || n == "listing" then
      (match ks with
       | .text t :: r => .el n a ((if t.startsWith "\n" then Node.text (t.drop 1).toString else .text t) :: r)
       | r => .el n a r)
    else .el n a ks
  | .text t => .text t
def fixPreL : List Node → List Node
  | [] => []
  | k :: ks => fixPre k :: fixPreL ks
end

/-! ## Styles and boxes -/

def wsC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

/-- The two faces: GNU Unifont (every family except Ahem) and the Ahem emulation. -/
structure Fonts where
  uni : Font.Face
  ahem : Font.Face
  /-- VP-B5: intrinsic size (w, h) of the decoded PNG behind an `<img src>` value; `none` when
  the source is not a decodable local PNG. Decoding happens before layout, in `Window`. -/
  img : String → Option (Nat × Nat) := fun _ => none

def faceOf (F : Fonts) (s : Sty) : Font.Face := if s.ahem then F.ahem else F.uni

def metOf (F : Fonts) (s : Sty) : Met :=
  let f := faceOf F s
  { fs := s.fs, ps := f.ps, asc := f.asc, lh := s.lhPx, ls := s.ls }

/-- Scaled advance of the space glyph of the style's face. -/
def spaceW (F : Fonts) (s : Sty) : Nat :=
  scl (metOf F s) ((faceOf F s).glyph ' ').1.cols

/-- text-transform on one word. `cont` = the word continues a word started in an earlier
text node (no space between): `capitalize` leaves it alone. `capitalize` title-cases the
first cased character. -/
def transform (tt : TT) (cont : Bool) (cs : List Char) : List Char :=
  match tt with
  | .none => cs
  | .upper => Font.toUpperFull cs
  | .lower => Font.toLowerFull cs
  | .cap =>
    -- title-case the first cased character of the word and of every part after a no-break
    -- space (a word separator, CSS Text 3 §2.1); a continued word's first part is left alone
    let rec go : Bool → List Char → List Char
      | _, [] => []
      | todo, c :: r =>
        if c == '\u00A0' then c :: go true r
        else if todo && Font.isCased c then Font.toTitle c ++ go false r
        else c :: go todo r
    go (!cont) cs

/-- Default-ignorable format characters drawn with no glyph and no advance (Unicode
DerivedCoreProperties subset: soft hyphen, combining grapheme joiner, ZWSP/ZWNJ/ZWJ, LRM/RLM,
bidi embedding controls, word joiner and invisible operators, BOM/ZWNBSP). -/
def ignorable (c : Char) : Bool :=
  let n := c.toNat
  n == 0xAD || n == 0x34F || n == 0x180E || (0x200B ≤ n && n ≤ 0x200F) || (0x202A ≤ n && n ≤ 0x202E) ||
  (0x2060 ≤ n && n ≤ 0x206F) || n == 0xFEFF

/-- Glyph bitmaps of a word; ignorable characters are dropped; uncovered code points get the
face's notdef and are reported. -/
def glyphsOf (f : Font.Face) (cs : List Char) : List Font.Bitmap × List Nat :=
  cs.foldr (fun c (acc : List Font.Bitmap × List Nat) =>
    if ignorable c then acc else
    let (b, ok) := f.glyph c
    (b :: acc.1, if ok then acc.2 else c.toNat :: acc.2)) ([], [])

/-- Text → atoms, by white-space mode (CSS 2.2 §16.6.1). `mid` = the previous inline content
ended inside a word. Returns the atoms, the code points the face does not cover, and whether
this text ends inside a word. `endLs` = the letter spacing after the last character when the
text ends at an element boundary. Structural on the character list. -/
def atomsOf (F : Fonts) (s : Sty) (mid : Bool) (endLs : Nat) (t : String) : List Atom × List Nat × Bool :=
  let f := faceOf F s
  let m := metOf F s
  let sw := spaceW F s + s.ls
  let wordA (cont : Bool) (tls : Nat) (cs : List Char) : Atom × List Nat :=
    let (gs, miss) := glyphsOf f (transform s.tt cont cs.reverse)
    (.word gs m s.color tls, miss)
  let rec go : List Char → Bool → List Char → List Atom → List Nat → List Atom × List Nat × Bool
    | [], cont, w, acc, miss =>
      if w.isEmpty then (acc.reverse, miss, cont && mid)
      else
        let (a, mi) := wordA cont endLs w
        -- the text ends inside a word if its last character is a letter or digit
        let endMid := match w with
          | c :: _ => c.isAlphanum || Font.isCased c
          | [] => false
        ((a :: acc).reverse, mi ++ miss, endMid)
    | c :: cs, cont, w, acc, miss =>
      if wsC c || c == '\u200B' then
        let (acc, miss) := if w.isEmpty then (acc, miss) else
          let (a, mi) := wordA cont s.ls w; (a :: acc, mi ++ miss)
        let a1 : Atom := if c == '\u200B' then .sp 0 (s.ws != .pre && s.ws != .nowrap) else match s.ws with
          | .normal => .sp (sw + s.wsp) true
          | .nowrap => .sp (sw + s.wsp) false
          | .preLine => if c == '\n' then .brk else .sp (sw + s.wsp) true
          | .pre => if c == '\n' then .brk else if c == '\t' then .tab (8 * sw) false else .gap (sw + s.wsp) false
          | .preWrap => if c == '\n' then .brk else if c == '\t' then .tab (8 * sw) true else .gap (sw + s.wsp) true
        go cs false [] (a1 :: acc) miss
      else go cs cont (c :: w) acc miss
  go t.toList mid [] [] []

def styleText : Node → String
  | .el _ _ kids => String.join (kids.map fun | .text t => t | _ => "")
  | .text _ => ""

mutual
def collectSheets : Node → List String × List String
  | .el n attrs kids =>
    let here : List String × List String :=
      if n == "style" then ([styleText (.el n attrs kids)], [])
      else if n == "link" then
        let rel := (attrs.lookup "rel").getD ""
        let href := (attrs.lookup "href").getD ""
        if lower rel == "stylesheet" && !(href.endsWith "ahem.css") then ([], ["link stylesheet " ++ href])
        else ([], [])
      else ([], [])
    let r := collectL kids
    (here.1 ++ r.1, here.2 ++ r.2)
  | .text _ => ([], [])
def collectL : List Node → List String × List String
  | [] => ([], [])
  | k :: ks =>
    let a := collectSheets k
    let b := collectL ks
    (a.1 ++ b.1, a.2 ++ b.2)
end

def splitWs (s : String) : List String :=
  (s.splitToList wsC).filter (· != "")

def elInfo (name : String) (attrs : List (String × String)) : ElInfo :=
  { name := name, id := attrs.lookup "id", classes := splitWs ((attrs.lookup "class").getD "") }

/-- Elements outside the subset (replaced, tables, lists, preformatted, form controls...). -/
def unsupportedEl : List String :=
  ["img", "input", "button", "select", "textarea", "video", "audio", "canvas", "svg", "math",
   "iframe", "object", "embed", "table", "tr", "td", "th", "tbody", "thead", "tfoot", "caption",
   "colgroup", "col", "li", "ruby", "marquee", "frameset", "frame", "picture", "listing",
   "xmp", "plaintext", "center", "font", "big", "small", "sub", "sup", "sup", "fieldset", "legend",
   "details", "summary", "progress", "meter", "dialog", "applet", "hr", "wbr", "ul", "ol", "dl", "dd", "dt", "menu", "dir"]

/-- A length in px when it is one; percentages and `auto` count as 0 on inline boxes (noted). -/
def pxL : Len → Nat
  | .px n => n
  | _ => 0

/-- VP-B6 spacer: a blank glyph `w` px wide in the style's font metrics at scale 1 (cell =
the font's content area, on the same baseline as the element's text). -/
def spacer (F : Fonts) (s : Sty) (w col : Nat) : Atom :=
  let m := metOf F s
  let hh := max 1 m.hPx
  .word [{ cols := w, nrows := 0, bits := 0 }] { fs := hh, ps := hh, asc := min m.ascPx hh, lh := max s.lhPx hh, ls := 0 } col 0

/-- HTML dimension attribute, integer subset: leading ASCII digits after optional spaces;
`none` when there are none or the value is a percentage. -/
def dimAttr (v : String) : Option Nat :=
  let cs := v.toList.dropWhile (· == ' ')
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty || (cs.drop ds.length).head? == some '%' || ds.length > 6 then none
  else some (ds.foldl (fun a c => 10 * a + (c.toNat - 48)) 0)

/-- VP-B6 displayed size of an image with intrinsic size `w0 × h0` and `width`/`height`
attributes: both given → both used; one given → the other keeps the aspect ratio, rounded
half up (`(2·a·h0 + w0) / (2·w0)`); none → intrinsic. Third result: a note ("" = none). -/
def imgSize (w0 h0 : Nat) (aw ah : Option String) : Nat × Nat × String :=
  let pw := aw.bind dimAttr
  let ph := ah.bind dimAttr
  let note := "; ".intercalate ((if aw.isSome && pw.isNone then ["width attribute not a non-negative integer (ignored)"] else []) ++
    (if ah.isSome && ph.isNone then ["height attribute not a non-negative integer (ignored)"] else []))
  match pw, ph with
  | some w, some h => (w, h, note)
  | some w, none => (w, if w0 == 0 then 0 else (2 * w * h0 + w0) / (2 * w0), note)
  | none, some h => (if h0 == 0 then 0 else (2 * h * w0 + h0) / (2 * h0), h, note)
  | none, none => (w0, h0, note)

/-- VP-B8: one Tab stop, in document order: link `k` (`links[k-1]`) or text field `j`
(`inputs[j-1]`). -/
inductive Stop where
  | link (k : Nat)
  | input (j : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- VP-B8: a text field's cell is tagged in the image-id bits (44-63) with `inputBase + j`;
real image ids stay below `inputBase`. -/
def inputBase : Nat := 2^19

/-- VP-B8 text field geometry: Unifont 16 px rows inside 2 px padding and a 1 px border; the
text baseline is 14 px below the text top, as for page text. -/
def fieldPad : Nat := 3
def fieldH : Nat := 16 + 2 * fieldPad
def fieldAsc : Nat := 14 + fieldPad

/-- `size` attribute: visible width in 8 px columns, default 20, kept within 1..200. -/
def fieldCols (a : Option String) : Nat := min 200 (max 1 ((a.bind dimAttr).getD 20))

/-- `<input>` is a text field when its `type` is missing, empty or `text` (ASCII case-insensitive). -/
def isTextInput (attrs : List (String × String)) : Bool :=
  match attrs.lookup "type" with
  | none => true
  | some t => let t := lower t; t == "" || t == "text"

inductive It where
  | blk (b : Box)
  | atom (a : Atom)
  deriving Inhabited

structure GS where
  notes : List String := []
  canvas : Option Nat := none
  /-- code points not covered by the face (drawn as the notdef box) -/
  missing : List Nat := []
  /-- the inline content so far ends inside a word (for `capitalize`) -/
  mid : Bool := false
  /-- VP-B5: `href` of every `<a href>` met, in document order; link id `k` is `links[k-1]` -/
  links : Array String := #[]
  /-- VP-B5: `src` of every laid-out `<img>`, in document order; image id `k` is `imgs[k-1]` -/
  imgs : Array String := #[]
  /-- VP-B6: displayed size (w, h) of every laid-out `<img>`, same order as `imgs` -/
  imgSz : Array (Nat × Nat) := #[]
  /-- VP-B6: every inline element box, in document order (pre-order): the inline id of its
  parent inline element (0 = none) and its computed style; inline id `k` is `inls[k-1]` -/
  inls : Array (Nat × Sty) := #[]
  /-- VP-B8: every laid-out `<input type=text>`, in document order: its `value` attribute and
  its width in columns; field id `j` is `inputs[j-1]` -/
  inputs : Array (String × Nat) := #[]
  /-- VP-B8: the Tab stops (links and text fields), in document order -/
  stops : Array Stop := #[]
  /-- VP-B9: every `<form>` met, in document order: its `action` attribute (missing = "") and
  its `method` attribute lower-cased (missing = "get"); form id `f` is `forms[f-1]` -/
  forms : Array (String × String) := #[]
  /-- VP-B9: the innermost enclosing form of the content being generated (0 = none) -/
  form : Nat := 0
  /-- VP-B9: per text field (same order as `inputs`): its form id (0 = none) and its `name`
  attribute (missing = "") -/
  inForm : Array (Nat × String) := #[]

/-- A run makes line boxes unless it is collapsible spaces only (preserved spaces, tabs and
forced breaks do make lines). -/
def hasWord : List Atom → Bool
  | [] => false
  | .sp _ _ :: r => hasWord r
  | _ :: _ => true

/-- Group a block container's items: maximal inline runs become anonymous blocks; runs of
collapsible white space only are dropped (they generate no line boxes, CSS 2.2 §9.2.2.1). The
first anonymous block of a container (no box before it) carries its text-indent. -/
def group (p : IPar) : List It → List Atom → List Box → List Box
  | [], run, acc => (if hasWord run.reverse then .inl { p with first := acc.isEmpty } run.reverse :: acc else acc).reverse
  | .atom a :: r, run, acc => group p r (a :: run) acc
  | .blk b :: r, run, acc =>
    group p r [] (b :: (if hasWord run.reverse then .inl { p with first := acc.isEmpty } run.reverse :: acc else acc))

def taOf : TA → TAlign
  | .left => .left | .right => .right | .center => .center

def iparOf (F : Fonts) (s : Sty) : IPar :=
  let m := metOf F s
  { sa := m.above, sd := m.below, ti := s.ti, ta := taOf s.ta, first := true }

def decorated (s : Sty) : Bool :=
  s.bg.isSome || s.bt.used != 0 || s.br.used != 0 || s.bb.used != 0 || s.bl.used != 0 ||
  s.pt != .px 0 || s.pr != .px 0 || s.pb != .px 0 || s.pl != .px 0 ||
  s.mt != .px 0 || s.mr != .px 0 || s.mb != .px 0 || s.ml != .px 0 ||
  s.w != .auto || s.h != .auto

mutual
def gen (F : Fonts) (rules : Array (Nat × Rule)) (anc : List ElInfo) (ps : Sty) (ols : Nat) (last : Bool) (g : GS) : Node → List It × GS
  | .text t =>
    -- the last text of an element ends at the element's boundary: the spacing after it is the
    -- enclosing element's (`ols`); otherwise the next content is a sibling element inside the
    -- same parent, whose spacing is the text's own
    let (as, miss, mid) := atomsOf F ps g.mid (if last then ols else ps.ls) t
    (as.map .atom, { g with missing := g.missing ++ miss, mid := mid })
  | .el n attrs kids =>
    if n == "#depth-limit" then
      let note := "nesting deeper than 512 elements (start tag dropped, content kept)"
      ([], if g.notes.contains note then g else { g with notes := g.notes ++ [note] })
    else
    let info := elInfo n attrs
    let inl := match attrs.lookup "style" with
      | some st => declsOf (tokenize st).toList
      | none => #[]
    let (s, notes) := computeStyle ps rules inl info anc
    let g := { g with notes := g.notes ++ notes ++
      (if (attrs.lookup "dir").map lower == some "rtl" then ["direction: rtl (dir attribute)"] else []) }
    -- background propagation to the canvas (CSS B&B 3 §2.11.2)
    let (s, g) :=
      if anc.isEmpty && s.bg.isSome then ({ s with bg := none }, { g with canvas := s.bg })
      else if n == "body" && anc.length == 1 && g.canvas.isNone && s.bg.isSome then
        ({ s with bg := none }, { g with canvas := s.bg })
      else (s, g)
    -- VP-B5 link tag: the colour carries the id of the innermost enclosing `<a href>` in its
    -- bits above 24 (`tagOf`); the painted colour is `color % 2^24`, unchanged.
    let ptag := ps.color / 2^24 % 2^20
    let (lk, g) :=
      if n == "a" then
        match attrs.lookup "href" with
        | some h => if g.links.size + 1 < 2^20 then (g.links.size + 1, { g with links := g.links.push h, stops := g.stops.push (.link (g.links.size + 1)) }) else (ptag, g)
        | none => (ptag, g)
      else (ptag, g)
    -- VP-B6 inline tag (bits 64+, `inlTag`): 4 × the id of the innermost enclosing inline
    -- element box (0 = none) + an edge flag (1 = left edge spacer, 2 = right edge spacer).
    -- A block box starts a new inline context (id 0); an inline element gets the next id.
    let piid := ps.color / 2^64 / 4
    let isInl := s.disp != .block && s.disp != .none && n != "br" && n != "img" &&
      !unsupportedEl.contains n
    let (iid, g) :=
      if s.disp == .block then (0, g)
      else if isInl && g.inls.size + 1 < 2^20 then
        (g.inls.size + 1, { g with inls := g.inls.push (piid, s) })
      else (piid, g)
    let s := { s with color := s.color % 2^24 + 2^24 * lk + 2^64 * (4 * iid) }
    -- keep the recorded style's colour tagged like the element's own
    let g := if isInl && iid == g.inls.size && iid != 0 then
      { g with inls := g.inls.set! (iid - 1) (piid, s) } else g
    if s.disp == .none then ([], g)
    else if n == "br" then ([.atom .brk], { g with mid := false })
    else if n == "img" then
      -- VP-B5: an `<img>` with a decodable local PNG is one inline atom: a word of one blank
      -- glyph whose cell is the image's displayed size (metrics at scale 1, baseline at the
      -- image bottom). Its colour carries the image id (bits 44-63), the link id and the
      -- inline tag. VP-B6: the displayed size follows the `width`/`height` attributes
      -- (`imgSize`); the pixels are scaled by nearest neighbour in `Nav.scaleNN`.
      let src := (attrs.lookup "src").getD ""
      match F.img src with
      | some (w0, h0) =>
        let (w, h, inote) := imgSize w0 h0 (attrs.lookup "width") (attrs.lookup "height")
        let g := if inote.isEmpty then g else { g with notes := g.notes ++ ["img " ++ src ++ ": " ++ inote] }
        if 0 < w && 0 < h && w ≤ 16384 && h ≤ 16384 && g.imgs.size + 1 < inputBase then
          let m : Met := { fs := h, ps := h, asc := h, lh := h, ls := 0 }
          let col := s.color + 2^44 * (g.imgs.size + 1)
          ([.atom (.word [{ cols := w, nrows := 0, bits := 0 }] m col 0)],
            { g with imgs := g.imgs.push src, imgSz := g.imgSz.push (w, h), mid := false })
        else ([], { g with notes := g.notes ++ ["img " ++ src ++ s!" displayed size {w}x{h} is zero or outside the size limits (not drawn)"] })
      | none => ([], { g with notes := g.notes ++ ["img " ++ src ++ " not loaded (not a decodable local PNG)"] })
    else if n == "input" && isTextInput attrs then
      -- VP-B8: a text field is one inline atom, like an image: a word of one blank glyph whose
      -- cell is the field's border box (`fieldCols` × 8 px + padding and border, `fieldH`
      -- tall), its baseline `fieldAsc` below the top. The cell's colour carries the field id
      -- in the image-id bits (`inputBase + j`); the field's contents are painted by the window
      -- from its edit buffer (`Nav.fieldItems`), not by the engine.
      if g.inputs.size + 1 < inputBase then
        let cols := fieldCols (attrs.lookup "size")
        let w := 8 * cols + 2 * fieldPad
        let m : Met := { fs := fieldH, ps := fieldH, asc := fieldAsc, lh := fieldH, ls := 0 }
        let j := g.inputs.size + 1
        let col := s.color + 2^44 * (inputBase + j)
        ([.atom (.word [{ cols := w, nrows := 0, bits := 0 }] m col 0)],
          { g with inputs := g.inputs.push ((attrs.lookup "value").getD "", cols),
                   stops := g.stops.push (.input j), mid := false,
                   inForm := g.inForm.push (g.form, (attrs.lookup "name").getD "") })
      else ([], { g with notes := g.notes ++ ["input: too many text fields (not drawn)"] })
    else if unsupportedEl.contains n then
      ([], { g with notes := g.notes ++ ["element " ++ n ++ (if n == "input" then " type=" ++ (attrs.lookup "type").getD "" else "")] })
    else
      -- VP-B9: a `<form>` gets the next form id; its content is generated with it as the
      -- innermost enclosing form, which is restored after the element.
      let saved := g.form
      let g := if n == "form" && g.forms.size + 1 < 2^20 then
        { g with forms := g.forms.push ((attrs.lookup "action").getD "",
                   ((attrs.lookup "method").map lower).getD "get"),
                 form := g.forms.size + 1 } else g
      let r := genL F rules (info :: anc) s ps.ls (if s.disp == .block then { g with mid := false } else g) kids
      let r := (r.1, { r.2 with form := saved })
      if s.disp == .block then
        ([.blk (.blk s (group (iparOf F s) r.1 [] []))], { r.2 with mid := false })
      else
        -- VP-B6: an inline element box. Its horizontal margin, border and padding take room
        -- on the line through spacer atoms: blank glyphs in the element's own font (so they
        -- sit on its baseline) whose cells are the margin (tagged with the parent's inline
        -- tag) and the border+padding (tagged with this element and an edge flag). Vertical
        -- padding and borders paint outside the line and do not move it (CSS 2.2 §10.8.1).
        let ml := pxL s.ml; let mr := pxL s.mr
        let lbp := s.bl.used + pxL s.pl; let rbp := s.br.used + pxL s.pr
        let sp := fun (w col : Nat) => if w == 0 then [] else [It.atom (spacer F s w col)]
        let pcol := ps.color % 2^64 + 2^64 * (4 * piid)
        let ecol := fun (e : Nat) => s.color % 2^64 + 2^64 * (4 * iid + e)
        let its := if iid == 0 || !isInl then r.1 else
          sp ml pcol ++ sp lbp (ecol 1) ++ r.1 ++ sp rbp (ecol 2) ++ sp mr pcol
        let pctNote := [s.ml, s.mr, s.pl, s.pr, s.pt, s.pb].any (fun l => match l with | .px _ => false | _ => true)
        (its, if pctNote then { r.2 with notes := r.2.notes ++ ["inline box percentage or auto margin/padding on " ++ n ++ " (used as 0)"] } else r.2)
def genL (F : Fonts) (rules : Array (Nat × Rule)) (anc : List ElInfo) (ps : Sty) (ols : Nat) (g : GS) : List Node → List It × GS
  | [] => ([], g)
  | k :: ks =>
    let a := gen F rules anc ps ols ks.isEmpty g k
    let b := genL F rules anc ps ols a.2 ks
    (a.1 ++ b.1, b.2)
end

/-! ## Painting -/

inductive Cmd where
  | rect (x y w h color : Nat)
  deriving Repr, Inhabited

def sideColor (s : Sty) (sd : Side) : Nat := sd.c.getD s.color

def paintElem (s : Sty) (b : Rect) : List Cmd :=
  let bg := match s.bg with | some c => [Cmd.rect b.x b.y b.w b.h c] | none => []
  let t := s.bt.used
  let bo := s.bb.used
  let l := s.bl.used
  let r := s.br.used
  let tb := min t b.h
  let bb := min bo (b.h - tb)
  let lw := min l b.w
  let rw := min r (b.w - lw)
  bg ++
  (if tb > 0 then [Cmd.rect b.x b.y b.w tb (sideColor s s.bt)] else []) ++
  (if bb > 0 then [Cmd.rect b.x (b.y + b.h - bb) b.w bb (sideColor s s.bb)] else []) ++
  (if lw > 0 then [Cmd.rect b.x (b.y + tb) lw (b.h - tb - bb) (sideColor s s.bl)] else []) ++
  (if rw > 0 then [Cmd.rect (b.x + b.w - rw) (b.y + tb) rw (b.h - tb - bb) (sideColor s s.br)] else [])

mutual
def paint : LBox → List Cmd
  | .node k b _ kids =>
    let here := match k with
      | .elem s => paintElem s b
      | .ink c => if b.w > 0 && b.h > 0 then [Cmd.rect b.x b.y b.w b.h c] else []
      | _ => []
    here ++ paintL kids
def paintL : List LBox → List Cmd
  | [] => []
  | k :: ks => paint k ++ paintL ks
end

/-! ## Whole pipeline -/

structure Out where
  canvas : Nat
  cmds : List Cmd
  notes : List String
  height : Nat
  root : LBox
  /-- VP-B5: link targets (id k ↦ links[k-1]) and image sources (id k ↦ imgs[k-1]) -/
  links : Array String := #[]
  imgs : Array String := #[]
  /-- VP-B6: displayed image sizes (same order as `imgs`) and the inline element boxes -/
  imgSz : Array (Nat × Nat) := #[]
  inls : Array (Nat × Sty) := #[]
  /-- VP-B8: text fields (`value`, columns) and the Tab stops in document order -/
  inputs : Array (String × Nat) := #[]
  stops : Array Stop := #[]
  /-- VP-B9: forms (action, method) and each text field's (form id, name) -/
  forms : Array (String × String) := #[]
  inForm : Array (Nat × String) := #[]

def hex4 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (4 - s.length) '0') ++ s

mutual
/-- Every character of every text node (after entity decoding). Structural. -/
def textChars : Node → List Char
  | .el _ _ kids => textCharsL kids
  | .text t => t.toList
def textCharsL : List Node → List Char
  | [] => []
  | k :: ks => textChars k ++ textCharsL ks
end

/-- Code points the document can draw: its text characters, their full case mappings, and
the space. -/
def wantedSet (doc : Node) : Std.HashSet Nat :=
  let cs := textChars doc
  let base : Std.HashSet Nat := (cs.foldl (fun (s : Std.HashSet Nat) c => s.insert c.toNat) {}).insert 0x20
  [Font.upperMap, Font.lowerMap, Font.titleMap].foldl (fun (s : Std.HashSet Nat) m =>
    cs.foldl (fun (s : Std.HashSet Nat) c =>
      ((m.get? c.toNat).getD []).foldl (fun (s : Std.HashSet Nat) d => s.insert d.toNat) s) s) base

/-- Render. `mkUni want` builds the Unifont face for the wanted code points. -/
def render (mkUni : (Nat → Bool) → Font.Face) (xml : Bool) (src : String) (vw : Nat := 800)
    (img : String → Option (Nat × Nat) := fun _ => none) : Out :=
  let doc := fixPre (parse xml src)
  let want := wantedSet doc
  let F : Fonts := { uni := mkUni (fun c => want.contains c), ahem := Font.ahemFace, img := img }
  let (sheets, linkNotes) := collectSheets doc
  let (ua, _) := parseStylesheet uaSheet
  let authored := sheets.map parseStylesheet
  let rules : Array (Nat × Rule) :=
    ua.map (fun r => (0, r)) ++ (authored.foldl (fun acc p => acc ++ p.1.map (fun r => (1, r))) #[])
  let dropNotes := authored.foldl (fun acc p => acc ++ p.2.toList.map fun
    | .atRule n => if n == "font-face" || n == "charset" || n == "namespace" then "" else "at-rule @" ++ n
    | .badSelector t => "selector " ++ t) ([] : List String)
  let rootSty : Sty := { disp := .block }
  let (items, g) := gen F rules [] rootSty 0 true {} doc
  let boxes := group (iparOf F rootSty) items [] []
  let rootBox : Box := match boxes with
    | [b] => b
    | bs => .blk { disp := .block } bs
  let (lb, h) := layoutRoot vw rootBox
  { canvas := g.canvas.getD 0xffffff, cmds := paint lb,
    notes := linkNotes ++ (dropNotes.filter (· != "")) ++ g.notes ++
      (if F.uni.bad > 0 then [s!"font: {F.uni.bad} malformed lines for wanted code points skipped"] else []) ++
      (g.missing.eraseDups.map fun c => "glyph missing in " ++ F.uni.name ++ " U+" ++ hex4 c ++ " (drawn as the notdef box)"),
    height := h, root := lb, links := g.links, imgs := g.imgs, imgSz := g.imgSz, inls := g.inls,
    inputs := g.inputs, stops := g.stops, forms := g.forms, inForm := g.inForm }

end Dom
