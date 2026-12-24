import Layout.Dom
import Shim.Wire
import Shim.Raster
import Shim.Ffi
import Png.Decode
import Nav

/-! `vpb9` — the VP-B3 engine in a window, with links, PNG images (VP-B5), inline element
boxes, Back navigation and image sizing (VP-B6), keyboard focus, Enter and Forward (VP-B7). Everything here is Lean;
the window, the blit and the input come through the five functions of `shim/vpshim.c`.

  vpb5 list FILE      the VP-B3 display list (same lines as `vpb3 FILE`; colours untagged)
  vpb5 items FILE     the display list with images, in paint order (`RECT …`, `IMG x y w h k src`),
                      the links (`LINK k href`) and the hit regions of links (`LINKBOX …`)
  (FILE ending in `.dl`: a display list saved as `vpb3` text, blitted as is.)
  vpb5 show FILE [--scroll N] [--grab G.ppm] [--ref R.ppm] [--wait]
        open an 800×600 window, blit, print `DRAWN …`; --grab: the shim's read-back of the
        window surface; --ref: the Lean-rendered reference frame (`Nav.rasterItems`)
  vpb5 run FILE [--frames DIR] [--timeout MS]
        interactive, the VP-B4 event loop plus links: a left-button press is hit-tested
        (`Nav.hitTest` on the page's regions at the page point `(x, y + scroll)`); if the
        topmost box there is inside an `<a href>` with a relative local path, that page is
        loaded and drawn at scroll 0. Log lines: `EVENT …`, `CLICK …`, `HIT …`, `NAVIGATE …`,
        `PAGE …`, `FRAME …`. Scrolling, Escape and close as in VP-B4.
  VP-B6: Backspace or mouse button 8 (SDL X1) goes Back through the page stack
  (`Nav.Hist`): `BACK path=… scroll=…`, then `PAGE` and `FRAME`; `BACK none` on an empty stack.
  VP-B7: Tab / Shift+Tab move the focus through the links in document order (`Nav.tabNext`,
  `Nav.tabPrev`); the focused link gets a 2 px ring (`Nav.ringItems`) painted after the page,
  and the page scrolls to show it: `FOCUS k href=… box=(x,y,w,h) scroll=…` or `FOCUS none`.
  Enter (or keypad Enter) on the focused link follows it exactly as a click does (the same
  `follow`): `ACTIVATE link=k href=…`, then the click's lines from `NAVIGATE`/`NAVBLOCKED` on;
  `ACTIVATE none` with no focus. Shift+Backspace or mouse button 9 (SDL X2) goes Forward
  (`Nav.Hist.forward`): `FORWARD path=… scroll=…`, `FORWARD none` when there is nothing ahead.
  `items` also prints `FOCUSBOX k x y w h` for every focus box of every link.
  VP-B8: `<input type=text>` fields join the Tab order (`Dom.Stop`, document order with the
  links; the focus `k` is stop `k`). With a field focused, text events insert at the caret
  (`Nav.Edit.insStr`), Backspace deletes before it (`Nav.Edit.bksp`), Left/Right move it; each
  edit logs `EDIT field=j op=… buf="…" caret=c view=v`. The field paints its border, text and,
  when focused, a 1 px caret (`Nav.fieldItems`). `FOCUS k field=j buf="…" caret=c box=…`.
  `items` also prints `STOP k link=l|field=j` and `FIELD j x y w h cols value`.
  VP-B9: Delete (`Nav.Edit.del`), Home (`Nav.Edit.home`) and End (`Nav.Edit.end_`) edit the
  focused field (with no field focused, Home/End scroll as before). Enter in a field of a
  `<form method=get>` submits it: the named fields of that form, in document order, are encoded
  by `Nav.Url.encQuery` (application/x-www-form-urlencoded over UTF-8) and the page
  `action?query` is loaded (`action` resolved like a link; empty `action`: the current page):
  `ACTIVATE field=j form=f`, `SUBMIT form=f method=get action=… url=…`, then the link lines;
  on a page reached with a query, `QUERYPARAM name=… value=…` per pair (`Nav.Url.decQuery`).
  A left click inside a field focuses it and puts the caret at the nearest character boundary
  (`Nav.caretFrom`): `CLICKFIELD field=j stop=k dx=… caret=c`, then `FOCUS …`. Leaving a page
  records its fields' edit states in the history entry (`Nav.Hist.save`); Back and Forward put
  them back: `FIELDS restored=n` and `FIELDSTATE field=j buf=… caret=…` per field.
  `items` also prints `FORM f action method` and `FIELDFORM j form=f name=…`.
  vpb7 inl FILE       glyph cells with their inline chains (`CELL x y w h edge chain…`) and the
                      inline fragments (`FRAG id x y w h first last link`), per line (`LINE`)
  vpb7 scale PNG W H OUT   write the PNG scaled to W×H by `Nav.scaleNN` as raw RGBA to OUT
Images: `<img src>` with a relative path to a PNG, decoded by the VP-L3 decoder (`Png.decode`)
before layout; drawn at the size given by `width`/`height` (`Dom.imgSize`), scaled by
`Nav.scaleNN` (nearest neighbour).
Font lookup is VP-B3's: `$VPB3_FONT_DIR`, else `<exe dir>/../../../fonts/`. -/

def W : Nat := 800
def H : Nat := 600

def readFonts : IO (List ByteArray × List String) := do
  let dir ← match (← IO.getEnv "VPB3_FONT_DIR") with
    | some d => pure (System.FilePath.mk d)
    | none => do
      let app ← IO.appPath
      pure ((app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)).getD "." / "fonts")
  let mut bs : List ByteArray := []
  let mut notes : List String := []
  for f in ["unifont-18.0.02.hex", "unifont_upper-18.0.02.hex"] do
    let p := dir / f
    try
      bs := bs ++ [← IO.FS.readBinFile p]
    catch _ =>
      notes := notes ++ [s!"font file {p} unreadable (its glyphs are drawn as the notdef box)"]
  return (bs, notes)

def hex6 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 (n % 0x1000000))
  String.ofList (List.replicate (6 - s.length) '0') ++ s

/-- A relative local reference: no scheme, not absolute, no NUL. The fragment and query are
dropped. `none`: not followed (and reported). -/
def localRef (href : String) : Option String :=
  let h := ((href.splitOn "#").headD "").splitOn "?" |>.headD ""
  if h.isEmpty || h.startsWith "/" || (h.splitOn ":").length > 1 || h.any (· == '\x00') then none
  else some h

/-- Drop `.` segments and fold `seg/..` pairs (a leading `..` that has nothing to fold stays). -/
def normPath (p : String) : String :=
  let abs := p.startsWith "/"
  let st := (p.splitOn "/").foldl (fun (acc : List String) seg =>
    if seg == "" || seg == "." then acc
    else if seg == ".." then (match acc with
      | [] => if abs then [] else [".."]
      | ".." :: _ => ".." :: acc
      | _ :: r => r)
    else seg :: acc) []
  (if abs then "/" else "") ++ "/".intercalate st.reverse

def resolve (page : String) (ref : String) : String :=
  normPath <| match (System.FilePath.mk page).parent with
  | some d => (d / ref).toString
  | none => ref

mutual
/-- `src` of every `<img>` element, in document order. Structural. -/
def imgSrcs : Dom.Node → List String
  | .el n attrs kids => (if n == "img" then ((attrs.lookup "src").map ([·])).getD [] else []) ++ imgSrcsL kids
  | .text _ => []
def imgSrcsL : List Dom.Node → List String
  | [] => []
  | k :: ks => imgSrcs k ++ imgSrcsL ks
end

/-- Decode the page's images (VP-L3 `Png.decode`), keyed by their `src` value. -/
def loadImages (path : String) (xml : Bool) (src : String) :
    IO (List (String × Png.Image) × List String) := do
  let mut got : List (String × Png.Image) := []
  let mut notes : List String := []
  for s in (imgSrcs (Dom.parse xml src)).eraseDups do
    match localRef s with
    | none => notes := notes ++ [s!"img {s}: not a relative local path"]
    | some r =>
      let p := resolve path r
      try
        let bs ← IO.FS.readBinFile p
        match Png.decode bs with
        | .ok im => got := got ++ [(s, im)]
        | .error e => notes := notes ++ [s!"img {s}: PNG decode error {repr e}"]
      catch _ => notes := notes ++ [s!"img {s}: unreadable file {p}"]
  return (got, notes)

/-- What the window shows. -/
structure Page where
  path : String
  canvas : Nat
  /-- the VP-B3 display list (rectangles with w, h > 0; colours untagged) -/
  rects : List (Nat × Nat × Nat × Nat × Nat)
  /-- the display list with images, paint order -/
  items : List Nav.DItem
  height : Nat
  regions : List Nav.Region := []
  links : Array String := #[]
  imgSrcs : Array String := #[]
  imgs : Array Png.Image := #[]
  /-- VP-B7: the focus boxes of link k at index k-1 (`Nav.focusBoxes`) -/
  boxes : Array (List Layout.Rect) := #[]
  notes : List String := []
  /-- VP-B8: the Tab stops in document order, the text fields' edit buffers (field j at
  index j-1), their border boxes, the face their glyphs come from and the font files -/
  stops : Array Dom.Stop := #[]
  fields : Array Nav.Edit := #[]
  cells : Array Layout.Rect := #[]
  fface : Option Font.Face := none
  fontBytes : List ByteArray := []
  /-- VP-B9: the forms (action, method) and each text field's (form id, name); 0 = no form -/
  forms : Array (String × String) := #[]
  inForm : Array (Nat × String) := #[]

def emptyImg : Png.Image := ⟨0, 0, ByteArray.empty⟩

/-- Render FILE with the VP-B3 pipeline plus links and images. -/
def renderFile (path : String) : IO (Dom.Out × List String × Bool × Array Png.Image × List ByteArray) := do
  let bytes ← IO.FS.readBinFile path
  let (src, badUtf8) := match String.fromUTF8? bytes with
    | some s => (s, false)
    | none => (String.ofList (bytes.data.toList.map fun (b : UInt8) =>
        if b.toNat < 0x80 then Char.ofNat b.toNat else '�'), true)
  let xml := path.endsWith ".xht" || path.endsWith ".xhtml"
  let (fontBytes, fnotes) ← readFonts
  let (got, inotes) ← loadImages path xml src
  let size := fun s => (got.lookup s).map fun im => (im.width, im.height)
  let o := Dom.render (fun want => (Font.loadHex want fontBytes).1) xml src 800 size
  let imgs := o.imgs.mapIdx fun k s =>
    let im := (got.lookup s).getD emptyImg
    let (w, h) := o.imgSz.getD k (im.width, im.height)
    if w == im.width && h == im.height then im else Nav.scaleNN im w h
  return (o, fnotes ++ inotes, badUtf8, imgs, fontBytes)

/-- A `.dl` file is a saved display list; anything else is a page rendered by the engine. -/
def parseList (src : String) : Option (Nat × List (Nat × Nat × Nat × Nat × Nat) × Nat) := do
  let mut canvas := 0xffffff
  let mut height := 0
  let mut acc : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  for line in src.splitOn "\n" do
    match (line.splitOn " ").filter (· != "") with
    | ["CANVAS", c] => canvas := ← hexVal c
    | ["RECT", x, y, w, h, c] =>
      acc := acc.push (← x.toNat?, ← y.toNat?, ← w.toNat?, ← h.toNat?, ← hexVal c)
    | ["HEIGHT", h] => height := ← h.toNat?
    | _ => pure ()
  return (canvas, acc.toList, height)
where
  hexVal (s : String) : Option Nat :=
    if s.isEmpty then none else s.foldl (fun a ch => do
      let v ← a
      let d ← if '0' ≤ ch ∧ ch ≤ '9' then some (ch.toNat - 48)
        else if 'a' ≤ ch ∧ ch ≤ 'f' then some (ch.toNat - 87)
        else if 'A' ≤ ch ∧ ch ≤ 'F' then some (ch.toNat - 55) else none
      return v * 16 + d) (some 0)

/-- VP-B8: the face a text field draws with: printable ASCII plus the characters `extra`. -/
def fieldFace (fb : List ByteArray) (extra : List Char) : Font.Face :=
  (Font.loadHex (fun c => (0x20 ≤ c ∧ c < 0x7f) ∨ extra.any (·.toNat == c)) fb).1

/-- VP-B9: a page path may carry a query (`page.html?name=value`): the file is the part before
the first `?`, the query the rest. -/
def filePart (p : String) : String := (p.splitOn "?").headD p
def queryPart (p : String) : Option String :=
  match p.splitOn "?" with
  | _ :: q :: r => some ("?".intercalate (q :: r))
  | _ => none

def loadPage (path : String) : IO Page := do
  let file := filePart path
  if file.endsWith ".dl" then
    match parseList (← IO.FS.readFile file) with
    | some (c, rs, h) =>
      return { path, canvas := c, rects := rs, height := h,
               items := rs.map fun (x, y, w, h, c) => .rect x y w h c }
    | none => throw (IO.userError s!"{path}: malformed display list")
  else
    let (o, notes, badUtf8, imgs, fb) ← renderFile file
    let rects := o.cmds.filterMap fun | .rect x y w h c => if w > 0 && h > 0 then some (x, y, w, h, c % 0x1000000) else none
    return { path, canvas := o.canvas, rects, height := o.height,
             items := (Nav.pageItems o.inls o.root).filter fun
               | .rect _ _ w h _ => w > 0 && h > 0
               | .img _ _ w h _ => w > 0 && h > 0,
             regions := Nav.pageRegions o.inls o.root, links := o.links, imgSrcs := o.imgs, imgs,
             boxes := Nav.stopBoxes o.stops o.root,
             stops := o.stops, fontBytes := fb, forms := o.forms, inForm := o.inForm,
             fields := o.inputs.map fun (v, _) => Nav.Edit.ofString v,
             cells := (Array.range o.inputs.size).map fun j => (Nav.fieldCell (j + 1) o.root).headD ⟨0, 0, 0, 0⟩,
             fface := if o.inputs.isEmpty then none else some (fieldFace fb (o.inputs.toList.flatMap fun (v, _) => v.toList)),
             notes := notes ++ (if badUtf8 then ["input bytes not valid UTF-8 (bytes >= 0x80 read as U+FFFD)"] else []) ++ o.notes.eraseDups }

def maxScroll (o : Page) : Nat := o.height - H

/-- VP-B8: every text field, painted after the page; the focused one with its caret. -/
def fieldsItems (o : Page) (f : Option Nat) : List Nav.DItem :=
  match o.fface with
  | none => []
  | some face =>
    (o.fields.toList.zipIdx.flatMap fun (e, j) =>
      Nav.fieldItems face (o.cells.getD j ⟨0, 0, 0, 0⟩) e (Nav.fieldAt o.stops f == some (j + 1))).filter fun
        | .rect _ _ w h _ => w > 0 && h > 0
        | .img _ _ w h _ => w > 0 && h > 0

/-- The display list with the focus ring of the focused link (VP-B7) painted last. -/
def itemsF (o : Page) (f : Option Nat) : List Nav.DItem :=
  o.items ++ fieldsItems o f ++ (Nav.ringItems o.boxes f).filter fun
    | .rect _ _ w h _ => w > 0 && h > 0
    | .img _ _ w h _ => w > 0 && h > 0

/-- Clip, encode and blit one frame (rectangles and images). Returns the number of records. -/
def blit (o : Page) (sy : Nat) (f : Option Nat := none) : IO Nat := do
  let (rs, pool) := Nav.frame W H sy o.imgs (itemsF o f)
  Shim.draw (UInt32.ofNat (o.canvas % 0x1000000)) (Shim.encode rs) pool
  return rs.length

def writeFrames (o : Page) (sy : Nat) (grab ref : Option String) (f : Option Nat := none) : IO Unit := do
  if let some g := grab then
    IO.FS.writeBinFile g (Shim.ppm W H (← Shim.grab))
  if let some r := ref then
    IO.FS.writeBinFile r (Shim.ppm W H (Nav.rasterItems W H sy o.canvas o.imgs (itemsF o f)))

def argVal (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

def scrollBy (o : Page) (sy : Nat) : Shim.Event → Option Nat
  | .wheel _ dy => some (if dy < 0 then min (sy + 40 * dy.natAbs) (maxScroll o) else sy - 40 * dy.natAbs)
  | .keyDown 0x40000051 _ => some (min (sy + 40) (maxScroll o))      -- Down
  | .keyDown 0x40000052 _ => some (sy - 40)                           -- Up
  | .keyDown 0x4000004E _ => some (min (sy + H) (maxScroll o))       -- PageDown
  | .keyDown 0x4000004B _ => some (sy - H)                            -- PageUp
  | .keyDown 0x4000004A _ => some 0                                   -- Home
  | .keyDown 0x4000004D _ => some (maxScroll o)                       -- End
  | _ => none

/-- VP-B7: the scroll that shows link k's first focus box with its ring (unchanged when it is
already inside the viewport). -/
def scrollTo (o : Page) (sy k : Nat) : Nat :=
  match o.boxes.getD (k - 1) [] with
  | [] => sy
  | r :: _ =>
    let top := r.y - Nav.ringW
    let bot := r.y + r.h + Nav.ringW
    if top < sy then top else if bot > sy + H then min (bot - H) (maxScroll o) else sy

/-- VP-B8: the log text of field `j`'s state. -/
def fieldStr (o : Page) (j : Nat) : String :=
  let e := o.fields.getD (j - 1) default
  let iw := (o.cells.getD (j - 1) ⟨0, 0, 0, 0⟩).w - 2 * Dom.fieldPad
  let v := match o.fface with
    | some face => Nav.viewStart (Nav.advs face e.buf) e.caret iw
    | none => 0
  s!"buf={reprStr (String.ofList e.buf)} caret={e.caret} view={v}"

/-- VP-B8: apply an edit to field `j`; the face is rebuilt when a character it lacks arrives. -/
def editField (o : Page) (j : Nat) (op : Nav.Edit → Nav.Edit) : Page :=
  let e' := op (o.fields.getD (j - 1) default)
  let face := match o.fface with
    | some f => if e'.buf.all (fun c => (f.glyph c).2) then f
      else fieldFace o.fontBytes ((o.fields.toList.flatMap (·.buf)) ++ e'.buf)
    | none => fieldFace o.fontBytes e'.buf
  { o with fields := o.fields.set! (j - 1) e', fface := some face }

/-- VP-B9: put back the fields' edit states recorded in a history entry (when the page still
has that many fields; otherwise the page's own values stay). -/
def restoreFields (o : Page) (fs : List Nav.Edit) : Page :=
  if fs.isEmpty || fs.length != o.fields.size then o else
  { o with fields := fs.toArray,
           fface := some (fieldFace o.fontBytes (fs.flatMap (·.buf))) }

/-- VP-B9: the caret a click `px` (page x) inside field `j` (border box `r`) gives: the nearest
character boundary among the characters shown from the current view start. -/
def clickCaret (o : Page) (j px : Nat) : Nat :=
  let e := o.fields.getD (j - 1) default
  let r := o.cells.getD (j - 1) ⟨0, 0, 0, 0⟩
  match o.fface with
  | none => e.caret
  | some face =>
    let ws := Nav.advs face e.buf
    let v := Nav.viewStart ws e.caret (r.w - 2 * Dom.fieldPad)
    min (v + Nav.caretFrom (ws.drop v) (px - (r.x + Dom.fieldPad))) e.buf.length

def boxStr (o : Page) (k : Nat) : String :=
  match o.boxes.getD (k - 1) [] with
  | [] => "none"
  | r :: _ => s!"({r.x},{r.y},{r.w},{r.h})"

def regionStr (r : Nav.Region) : String := s!"box=({r.x},{r.y},{r.w},{r.h}) link={r.link}"

/-- The event loop. Structural on `fuel`. State: the page stack, the page, the scroll, the
frame counter, and (VP-B7) the focused link. -/
def loop (out : IO.FS.Stream) (frames : Option String) (timeout : UInt32) :
    Nat → Nav.Hist → Page → Nat → Nat → Option Nat → IO UInt32
  | 0, _, _, _, _, _ => do out.putStrLn "FUEL"; out.flush; return 4
  | fuel+1, hist, o, sy, n, foc => do
  let rec_ ← Shim.next timeout
  match Shim.decode rec_ with
  | none => out.putStrLn "TIMEOUT"; out.flush; return 3
  | some e =>
    out.putStrLn s!"EVENT {e.kind} {reprStr e}"
    out.flush
    let redraw (o : Page) (sy : Nat) (f : Option Nat := none) : IO Unit := do
      let k ← blit o sy f
      out.putStrLn s!"FRAME {n+1} page={o.path} scroll={sy} records={k}"
      if let some d := frames then
        writeFrames o sy (some s!"{d}/frame-{n+1}.grab.ppm") (some s!"{d}/frame-{n+1}.ref.ppm") f
        out.putStrLn s!"FRAMEFILES {n+1}"
      out.flush
    -- VP-B9: the decoded query of a page reached with one
    let logQuery (p : String) : IO Unit := do
      if let some q := queryPart p then
        for (k, v) in Nav.Url.decQuery q do
          out.putStrLn s!"QUERYPARAM name={reprStr k} value={reprStr v}"
        out.flush
    -- VP-B9: put back the fields recorded in the history entry, and log them
    let restore (o' : Page) (fs : List Nav.Edit) : IO Page := do
      let o'' := restoreFields o' fs
      if o''.fields.size > 0 then
        out.putStrLn s!"FIELDS restored={if fs.isEmpty || fs.length != o'.fields.size then 0 else fs.length} of={o'.fields.size}"
        for j in List.range o''.fields.size do
          out.putStrLn s!"FIELDSTATE field={j+1} {fieldStr o'' (j+1)}"
        out.flush
      return o''
    let saved := hist.save sy o.fields.toList
    -- VP-B6 Back: pop the page stack (`Nav.Hist.back`), reload that page, restore its scroll
    let goBack : IO UInt32 := do
      match saved.back with
      | none => out.putStrLn "BACK none"; out.flush; loop out frames timeout fuel hist o sy n foc
      | some h' =>
        out.putStrLn s!"BACK path={h'.cur.path} scroll={h'.cur.scroll} depth={h'.stack.length}"
        out.flush
        try
          let o' ← loadPage h'.cur.path
          let sy' := min h'.cur.scroll (maxScroll o')
          out.putStrLn s!"PAGE {o'.path} items={o'.items.length} images={o'.imgs.size} links={o'.links.size} height={o'.height}"
          logQuery o'.path
          let o' ← restore o' h'.cur.fields
          redraw o' sy'
          loop out frames timeout fuel h' o' sy' (n+1) none
        catch err =>
          out.putStrLn s!"BACKERROR {err}"; out.flush
          loop out frames timeout fuel hist o sy n foc
    -- VP-B7 Forward: pop `fwd` (`Nav.Hist.forward`), reload that page, restore its scroll
    let goForward : IO UInt32 := do
      match saved.forward with
      | none => out.putStrLn "FORWARD none"; out.flush; loop out frames timeout fuel hist o sy n foc
      | some h' =>
        out.putStrLn s!"FORWARD path={h'.cur.path} scroll={h'.cur.scroll} depth={h'.stack.length} ahead={h'.fwd.length}"
        out.flush
        try
          let o' ← loadPage h'.cur.path
          let sy' := min h'.cur.scroll (maxScroll o')
          out.putStrLn s!"PAGE {o'.path} items={o'.items.length} images={o'.imgs.size} links={o'.links.size} height={o'.height}"
          logQuery o'.path
          let o' ← restore o' h'.cur.fields
          redraw o' sy'
          loop out frames timeout fuel h' o' sy' (n+1) none
        catch err =>
          out.putStrLn s!"FORWARDERROR {err}"; out.flush
          loop out frames timeout fuel hist o sy n foc
    -- Loading a new page (a link, Enter on a link, a form submission): one function
    let goTo (p : String) : IO UInt32 := do
      try
        let o' ← loadPage p
        out.putStrLn s!"PAGE {o'.path} items={o'.items.length} images={o'.imgs.size} links={o'.links.size} height={o'.height}"
        logQuery o'.path
        redraw o' 0
        let hist' := saved.visit p
        out.putStrLn s!"HISTORY depth={hist'.stack.length}"
        loop out frames timeout fuel hist' o' 0 (n+1) none
      catch err =>
        out.putStrLn s!"NAVERROR {err}"; out.flush
        loop out frames timeout fuel hist o sy n foc
    -- Following a link: one function for a click and for Enter (VP-B7)
    let follow (href : String) : IO UInt32 := do
      match localRef href with
      | none => out.putStrLn s!"NAVBLOCKED href={href} (not a relative local path)"; out.flush
                loop out frames timeout fuel hist o sy n foc
      | some ref =>
        let p := resolve (filePart o.path) ref
        out.putStrLn s!"NAVIGATE href={href} path={p}"
        out.flush
        goTo p
    -- VP-B9: Enter in field j submits its form (GET only)
    let submit (j : Nat) : IO UInt32 := do
      let (fid, _) := o.inForm.getD (j - 1) (0, "")
      if fid == 0 then
        out.putStrLn s!"ACTIVATE field={j} (no form)"; out.flush; loop out frames timeout fuel hist o sy n foc
      else
      let (action, method) := o.forms.getD (fid - 1) ("", "get")
      out.putStrLn s!"ACTIVATE field={j} form={fid}"
      if method != "get" then
        out.putStrLn s!"SUBMITBLOCKED form={fid} method={method} (only GET is submitted)"; out.flush
        loop out frames timeout fuel hist o sy n foc
      else
      let base := if action.isEmpty then some (filePart o.path)
        else (localRef action).map (resolve (filePart o.path))
      match base with
      | none =>
        out.putStrLn s!"SUBMITBLOCKED form={fid} action={action} (not a relative local path)"; out.flush
        loop out frames timeout fuel hist o sy n foc
      | some b =>
        let pairs := o.inForm.toList.zipIdx.filterMap fun ((f, nm), i) =>
          if f == fid && !nm.isEmpty then some (nm, String.ofList (o.fields.getD i default).buf) else none
        let url := b ++ "?" ++ Nav.Url.encQuery pairs
        out.putStrLn s!"SUBMIT form={fid} method=get action={reprStr action} fields={pairs.length} url={url}"
        out.flush
        goTo url
    -- VP-B7 focus: move it, scroll the focused link into view, redraw with its ring
    let moveFocus (f : Option Nat) : IO UInt32 := do
      match f with
      | none => out.putStrLn "FOCUS none"; out.flush; loop out frames timeout fuel hist o sy n none
      | some k =>
        let sy' := scrollTo o sy k
        match o.stops[k-1]? with
        | some (.input j) => out.putStrLn s!"FOCUS {k} field={j} {fieldStr o j} box={boxStr o k} scroll={sy'}"
        | some (.link l) => out.putStrLn s!"FOCUS {k} href={o.links.getD (l-1) ""} box={boxStr o k} scroll={sy'}"
        | none => out.putStrLn s!"FOCUS {k} none box={boxStr o k} scroll={sy'}"
        redraw o sy' f
        loop out frames timeout fuel hist o sy' (n+1) f
    -- VP-B8: an edit of the focused text field
    let edit (j : Nat) (name : String) (op : Nav.Edit → Nav.Edit) : IO UInt32 := do
      let o' := editField o j op
      out.putStrLn s!"EDIT field={j} op={name} {fieldStr o' j}"
      redraw o' sy foc
      loop out frames timeout fuel hist o' sy (n+1) foc
    let fld := Nav.fieldAt o.stops foc
    let scroll : IO UInt32 :=
      match scrollBy o sy e with
      | none => loop out frames timeout fuel hist o sy n foc
      | some sy' => do redraw o sy' foc; loop out frames timeout fuel hist o sy' (n+1) foc
    match e with
    | .quit => out.putStrLn "QUIT"; out.flush; return 0
    | .keyDown 27 _ => out.putStrLn "QUIT"; out.flush; return 0
    | .buttonDown 1 x y =>
      if x < 0 ∨ y < 0 then loop out frames timeout fuel hist o sy n foc else
      let px := x.toNat
      let py := y.toNat + sy
      out.putStrLn s!"CLICK window=({x},{y}) page=({px},{py}) scroll={sy}"
      -- VP-B9: a click inside a text field focuses it, caret at the nearest boundary
      match o.cells.toList.zipIdx.find? (fun (r, _) => r.x ≤ px && px < r.x + r.w && r.y ≤ py && py < r.y + r.h) with
      | some (r, j0) =>
        let j := j0 + 1
        let k := o.stops.toList.idxOf (.input j) + 1
        let c := clickCaret o j px
        let o' := editField o j fun e => ⟨e.buf, c⟩
        out.putStrLn s!"CLICKFIELD field={j} stop={k} dx={px - (r.x + Dom.fieldPad)} caret={c}"
        out.putStrLn s!"FOCUS {k} field={j} {fieldStr o' j} box={boxStr o' k} scroll={sy}"
        redraw o' sy (some k)
        loop out frames timeout fuel hist o' sy (n+1) (some k)
      | none =>
      match Nav.hitTest o.regions px py with
      | none => out.putStrLn "HIT none"; out.flush; loop out frames timeout fuel hist o sy n foc
      | some r =>
        out.putStrLn s!"HIT {regionStr r}"
        match Nav.navTarget o.links o.regions px py with
        | none => out.putStrLn "NOLINK"; out.flush; loop out frames timeout fuel hist o sy n foc
        | some href =>
          follow href
    | .text s =>
      match fld with
      | some j => edit j s!"type text={reprStr s}" (Nav.Edit.insStr s.toList)
      | none => loop out frames timeout fuel hist o sy n foc
    | .keyDown 8 mods =>
      match fld with
      | some j => edit j "bksp" Nav.Edit.bksp                              -- Backspace in a field
      | none => if mods % 4 ≠ 0 then goForward else goBack   -- Shift+Backspace: Forward
    | .keyDown 0x40000050 _ =>
      match fld with
      | some j => edit j "left" Nav.Edit.left
      | none => loop out frames timeout fuel hist o sy n foc
    | .keyDown 0x4000004F _ =>
      match fld with
      | some j => edit j "right" Nav.Edit.right
      | none => loop out frames timeout fuel hist o sy n foc
    | .keyDown 0x7F _ =>                                                    -- Delete
      match fld with
      | some j => edit j "del" Nav.Edit.del
      | none => loop out frames timeout fuel hist o sy n foc
    | .keyDown 0x4000004A _ =>                                              -- Home
      match fld with
      | some j => edit j "home" Nav.Edit.home
      | none => scroll
    | .keyDown 0x4000004D _ =>                                              -- End
      match fld with
      | some j => edit j "end" Nav.Edit.end_
      | none => scroll
    | .buttonDown 4 _ _ => goBack
    | .buttonDown 5 _ _ => goForward                                      -- X button 9 (SDL X2)
    | .keyDown 9 mods => moveFocus (if mods % 4 ≠ 0 then Nav.tabPrev o.stops.size foc else Nav.tabNext o.stops.size foc)
    | .keyDown 13 _ | .keyDown 0x40000058 _ =>
      match foc with
      | none => out.putStrLn "ACTIVATE none"; out.flush; loop out frames timeout fuel hist o sy n foc
      | some k =>
        match fld, Nav.linkAt o.stops foc with
        | some j, _ => submit j
        | none, none => out.putStrLn s!"ACTIVATE stop={k} none"; out.flush; loop out frames timeout fuel hist o sy n foc
        | none, some l =>
        match Nav.enterTarget o.links (some l) with
        | none => out.putStrLn s!"ACTIVATE link={k} none"; out.flush; loop out frames timeout fuel hist o sy n foc
        | some href => out.putStrLn s!"ACTIVATE link={k} href={href}"; follow href
    | _ => scroll

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | "list" :: path :: _ =>
    let (o, fnotes, badUtf8, _, _) ← renderFile path
    out.putStrLn s!"CANVAS {hex6 o.canvas}"
    for c in o.cmds do
      match c with
      | .rect x y w h c => if w > 0 && h > 0 then out.putStrLn s!"RECT {x} {y} {w} {h} {hex6 c}"
    for n in fnotes do out.putStrLn s!"UNSUPPORTED {n}"
    if badUtf8 then out.putStrLn "UNSUPPORTED input bytes not valid UTF-8 (bytes >= 0x80 read as U+FFFD)"
    for n in o.notes.eraseDups do out.putStrLn s!"UNSUPPORTED {n}"
    out.putStrLn s!"HEIGHT {o.height}"
    return 0
  | "items" :: path :: _ =>
    let o ← loadPage path
    out.putStrLn s!"CANVAS {hex6 o.canvas}"
    for d in o.items do
      match d with
      | .rect x y w h c => out.putStrLn s!"RECT {x} {y} {w} {h} {hex6 c}"
      | .img x y w h k => out.putStrLn s!"IMG {x} {y} {w} {h} {k} {o.imgSrcs.getD (k-1) ""}"
    for (h, k) in o.links.toList.zipIdx do out.putStrLn s!"LINK {k+1} {h}"
    -- link regions taller than 1 px (glyph cells, image cells, element boxes; ink runs omitted)
    for r in o.regions do
      if r.link ≠ 0 && r.h > 1 then out.putStrLn s!"LINKBOX {r.link} {r.x} {r.y} {r.w} {r.h}"
    for (bs, k) in o.boxes.toList.zipIdx do
      for r in bs do out.putStrLn s!"FOCUSBOX {k+1} {r.x} {r.y} {r.w} {r.h}"
    for (st, k) in o.stops.toList.zipIdx do
      match st with
      | .link l => out.putStrLn s!"STOP {k+1} link={l}"
      | .input j => out.putStrLn s!"STOP {k+1} field={j}"
    for (r, j) in o.cells.toList.zipIdx do
      out.putStrLn s!"FIELD {j+1} {r.x} {r.y} {r.w} {r.h} {o.fields.getD j default |>.buf.length} {reprStr (String.ofList (o.fields.getD j default).buf)}"
    for ((a, m), f) in o.forms.toList.zipIdx do out.putStrLn s!"FORM {f+1} {reprStr a} {m}"
    for ((f, nm), j) in o.inForm.toList.zipIdx do out.putStrLn s!"FIELDFORM {j+1} form={f} name={reprStr nm}"
    for n in o.notes do out.putStrLn s!"UNSUPPORTED {n}"
    out.putStrLn s!"HEIGHT {o.height}"
    return 0
  | "inl" :: path :: _ =>
    let (o, _, _, _, _) ← renderFile path
    for nd in Nav.nodes o.root do
      match nd with
      | .node .line b _ kids =>
        out.putStrLn s!"LINE {b.x} {b.y} {b.w} {b.h}"
        for cl in Nav.cellsOf o.inls kids do
          out.putStrLn s!"CELL {cl.r.x} {cl.r.y} {cl.r.w} {cl.r.h} {cl.edge} {" ".intercalate (cl.chain.map toString)}"
        for f in Nav.lineFrags o.inls nd do
          out.putStrLn s!"FRAG {f.id} {f.r.x} {f.r.y} {f.r.w} {f.r.h} {f.first} {f.last} {(Nav.fragRegion o.inls f).link}"
      | _ => pure ()
    for ((pr, st), k) in o.inls.toList.zipIdx do
      let v := Nav.vertOf o.inls (k + 1)
      out.putStrLn s!"INLS {k+1} parent={pr} vert={v.1},{v.2} bg={(st.bg.map hex6).getD "-"}"
    return 0
  | "scale" :: png :: ws :: hs :: dst :: _ =>
    match Png.decode (← IO.FS.readBinFile png), ws.toNat?, hs.toNat? with
    | .ok im, some w, some h =>
      IO.FS.writeBinFile dst (Nav.scaleNN im w h).pixels
      out.putStrLn s!"SCALED {png} {im.width}x{im.height} -> {w}x{h} bytes={w*h*4}"
      return 0
    | _, _, _ => out.putStrLn s!"SCALEERROR {png}"; return 1
  | "show" :: path :: rest =>
    let o ← loadPage path
    let sy := min ((argVal rest "--scroll").bind String.toNat? |>.getD 0) (maxScroll o)
    Shim.openWin (UInt32.ofNat W) (UInt32.ofNat H)
    try
      let k ← blit o sy
      writeFrames o sy (argVal rest "--grab") (argVal rest "--ref")
      out.putStrLn s!"DRAWN scroll={sy} records={k} displaylist={o.items.length} images={o.imgs.size} height={o.height}"
      out.flush
      if rest.contains "--wait" then discard <| (← IO.getStdin).getLine
    finally
      Shim.close
    return 0
  | "run" :: path :: rest =>
    let o ← loadPage path
    let timeout := UInt32.ofNat ((argVal rest "--timeout").bind String.toNat? |>.getD 30000)
    Shim.openWin (UInt32.ofNat W) (UInt32.ofNat H)
    try
      let k ← blit o 0
      out.putStrLn s!"READY page={o.path} records={k} height={o.height} maxScroll={maxScroll o} links={o.links.size} images={o.imgs.size}"
      out.flush
      loop out (argVal rest "--frames") timeout 1000000 { cur := ⟨o.path, 0, []⟩ } o 0 0 none
    finally
      Shim.close
  | _ =>
    IO.eprintln "usage: vpb9 inl FILE | scale PNG W H OUT | list FILE | items FILE | show FILE [--scroll N] [--grab G] [--ref R] [--wait] | run FILE [--frames DIR] [--timeout MS]"
    return 2
