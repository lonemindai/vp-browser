import Nav.Focus
import Nav.Edit

/-! VP-B8: Tab stops (links and text fields) and painting a text field.

**Tab stops.** The engine lists the page's Tab stops in document order (`Dom.Stop`, pushed by
`Dom.gen` in its pre-order walk when it meets an `<a href>` or an `<input type=text>`). The
focus is `none` or a stop index `k`, meaning `stops[k-1]`; Tab and Shift+Tab are VP-B7's
`tabNext`/`tabPrev` over the number of stops.

* `focus_order_any`: for any table, Tab pressed 1, 2, …, n times from no focus visits the
  table's entries in order; `focus_order_stops` is it for the stop table, so **focus order is
  the stop table's order (document order), inputs included**. VP-B7's `focus_order` is the
  same statement for the link table.
* `stopBoxes_links`: on a page whose stops are only its links (no text field) the focus boxes
  are exactly VP-B7's, so nothing about focus changes there.
* `fieldCell_mem`: the focus box of a text field is its cell: every cell the layout tags with
  field `j` is among field `j`'s focus boxes, so the ring (`ringOf`, 2 px outside) surrounds
  the field.

**Painting a field** (`fieldItems`), on top of the page and under the ring: a 1 px border
(#767676), a white inside, the visible part of the edit buffer in black Unifont glyphs, and,
when the field has the focus, a 1 px × 16 px black caret before character `caret`. When the
text is wider than the field, the view starts at the first character `v` from which the text
up to the caret, plus the caret's pixel, fits (`viewStart`). -/
namespace Nav
open Layout

/-- The focus boxes of every stop, stop `k` at index `k-1`: a link's are VP-B7's
`focusBoxes`, a text field's is its cell. -/
def fieldCell (j : Nat) (root : LBox) : List Rect :=
  (nodes root).filterMap fun
    | .node (.glyph c) b _ _ => if imgOf c = Dom.inputBase + j then some b else none
    | _ => none

def stopBoxes (stops : Array Dom.Stop) (root : LBox) : Array (List Rect) :=
  stops.map fun
    | .link k => focusBoxes k root
    | .input j => fieldCell j root

/-- The text field at a stop (`none`: no focus, or the stop is a link). -/
def fieldAt (stops : Array Dom.Stop) : Option Nat → Option Nat
  | none => none
  | some k => match stops[k - 1]? with
    | some (.input j) => some j
    | _ => none

/-- The link at a stop (`none`: no focus, or the stop is a text field). -/
def linkAt (stops : Array Dom.Stop) : Option Nat → Option Nat
  | none => none
  | some k => match stops[k - 1]? with
    | some (.link l) => some l
    | _ => none

/-- **Tab visits any table in order.** -/
theorem focus_order_any {α : Type} (t : Array α) :
    (List.range t.size).map (fun i => (presses (tabNext t.size) (i + 1) none).bind fun k => t[k - 1]?)
      = t.toList.map some := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [tab_iter h1]
    simp [h1]

/-- **Focus order is document order, text fields included.** Pressing Tab 1, 2, …, n times
from no focus focuses the stops `stops[0], …, stops[n-1]` in turn: the engine's stop table
(links and text fields) in document order. -/
theorem focus_order_stops (stops : Array Dom.Stop) :
    (List.range stops.size).map (fun i => (presses (tabNext stops.size) (i + 1) none).bind fun k => stops[k - 1]?)
      = stops.toList.map some := focus_order_any stops

/-- On a page with links only, the stop table is `link 1, …, link n`, and the focus boxes are
VP-B7's. -/
theorem stopBoxes_links (n : Nat) (root : LBox) :
    stopBoxes ((Array.range n).map fun i => Dom.Stop.link (i + 1)) root
      = (Array.range n).map fun i => focusBoxes (i + 1) root := by
  simp [stopBoxes, Array.map_map, Function.comp_def]

/-- A text field's cell is one of its focus boxes. -/
theorem fieldCell_mem (j : Nat) (root : LBox) (col : Nat) (b c : Rect) (kids : List LBox)
    (hn : LBox.node (.glyph col) b c kids ∈ nodes root) (hj : imgOf col = Dom.inputBase + j) :
    b ∈ fieldCell j root := by
  unfold fieldCell
  rw [List.mem_filterMap]
  exact ⟨_, hn, by simp [hj]⟩

/-! ## Painting -/

def fieldBorderRGB : Nat := 0x767676
def fieldBgRGB : Nat := 0xffffff
def fieldTextRGB : Nat := 0x000000
def caretRGB : Nat := 0x000000

/-- Advance of each character: its Unifont bitmap width (8 or 16 px). -/
def advs (face : Font.Face) (cs : List Char) : List Nat := cs.map fun c => (face.glyph c).1.cols

/-- The first character shown: the least `v ≤ caret` with the text from `v` to the caret plus
the caret's 1 px within `iw`. Structural on `fuel`. -/
def viewFrom (ws : List Nat) (caret iw : Nat) : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v =>
    if ((ws.drop v).take (caret - v)).sum + 1 ≤ iw ∨ caret ≤ v then v else viewFrom ws caret iw fuel (v + 1)

def viewStart (ws : List Nat) (caret iw : Nat) : Nat := viewFrom ws caret iw (caret + 1) 0

/-- Ink rectangles of glyph `g` with its top-left at `(x, y)` (scale 1). -/
def glyphInk (g : Font.Bitmap) (x y rgb : Nat) : List DItem :=
  (Layout.inkRuns g).map fun (i, j0, j1) => .rect (x + j0) (y + i) (j1 - j0) 1 rgb

/-- Glyphs from `x` while they fit before `xmax` (first one that does not fit stops it). -/
def textInk (face : Font.Face) (y xmax : Nat) : List Char → Nat → List DItem
  | [], _ => []
  | c :: cs, x =>
    let g := (face.glyph c).1
    if x + g.cols ≤ xmax then glyphInk g x y fieldTextRGB ++ textInk face y xmax cs (x + g.cols) else []

/-- The display items of a text field with border box `r`, buffer `e`, focused or not. -/
def fieldItems (face : Font.Face) (r : Rect) (e : Edit) (focused : Bool) : List DItem :=
  let p := Dom.fieldPad
  let iw := r.w - 2 * p
  let ws := advs face e.buf
  let v := viewStart ws e.caret iw
  let tx := r.x + p
  let ty := r.y + p
  let border := [DItem.rect r.x r.y r.w 1 fieldBorderRGB, .rect r.x (r.y + r.h - 1) r.w 1 fieldBorderRGB,
    .rect r.x (r.y + 1) 1 (r.h - 2) fieldBorderRGB, .rect (r.x + r.w - 1) (r.y + 1) 1 (r.h - 2) fieldBorderRGB]
  let bg := [DItem.rect (r.x + 1) (r.y + 1) (r.w - 2) (r.h - 2) fieldBgRGB]
  let text := textInk face ty (tx + iw) (e.buf.drop v) tx
  let cx := ((ws.drop v).take (e.caret - v)).sum
  let caret := if focused then [DItem.rect (tx + cx) ty 1 16 caretRGB] else []
  border ++ bg ++ text ++ caret


/-! ## VP-B9: click-to-focus caret placement

A click at `dx` pixels right of a field's text origin puts the caret at the character boundary
nearest to the click: walk the advances, and stop before a character when the click is in its
left half (`2*dx < w`). -/

/-- The caret index for a click `dx` px right of the first shown character, over advances `ws`. -/
def caretFrom : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, dx => if 2 * dx < w then 0 else 1 + caretFrom ws (dx - w)

theorem caretFrom_le (ws : List Nat) (dx : Nat) : caretFrom ws dx ≤ ws.length := by
  induction ws generalizing dx with
  | nil => simp [caretFrom]
  | cons w ws ih =>
    simp only [caretFrom, List.length_cons]
    split
    · omega
    · have := ih (dx - w); omega

/-- A click at or past the end of the text puts the caret at the end. -/
theorem caretFrom_far (ws : List Nat) (dx : Nat) (h : ws.sum ≤ dx) : caretFrom ws dx = ws.length := by
  induction ws generalizing dx with
  | nil => simp [caretFrom]
  | cons w ws ih =>
    simp only [List.sum_cons] at h
    simp only [caretFrom, List.length_cons]
    rw [ite_eq_right (by omega), ih (dx - w) (by omega)]
    omega

/-- **Nearest boundary, right side.** The click is left of the middle of the character after
the caret (when there is one). -/
theorem caretFrom_upper (ws : List Nat) (dx : Nat) (h : caretFrom ws dx < ws.length) :
    2 * dx < 2 * (ws.take (caretFrom ws dx)).sum + ws.getD (caretFrom ws dx) 0 := by
  induction ws generalizing dx with
  | nil => simp at h
  | cons w ws ih =>
    by_cases hw : 2 * dx < w
    · simp [caretFrom, hw]
    · have e : caretFrom (w :: ws) dx = caretFrom ws (dx - w) + 1 := by
        simp [caretFrom, hw]; omega
      rw [e] at h ⊢
      simp only [List.length_cons] at h
      have := ih (dx - w) (by omega)
      simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
      omega

/-- **Nearest boundary, left side.** With positive advances (Unifont: 8 or 16 px), the click
is at or right of the middle of the character before the caret (when there is one). -/
theorem caretFrom_lower (ws : List Nat) (dx : Nat) (hp : ∀ w ∈ ws, 0 < w)
    (h : 0 < caretFrom ws dx) :
    2 * (ws.take (caretFrom ws dx - 1)).sum + ws.getD (caretFrom ws dx - 1) 0 ≤ 2 * dx := by
  induction ws generalizing dx with
  | nil => simp [caretFrom] at h
  | cons w ws ih =>
    by_cases hw : 2 * dx < w
    · simp [caretFrom, hw] at h
    · have e : caretFrom (w :: ws) dx = caretFrom ws (dx - w) + 1 := by
        simp [caretFrom, hw]; omega
      rw [e]
      simp only [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos (caretFrom ws (dx - w)) with h0 | h0
      · rw [h0]; simp; omega
      · have hp' : ∀ v ∈ ws, 0 < v := fun v hv => hp v (List.mem_cons_of_mem _ hv)
        have := ih (dx - w) hp' h0
        obtain ⟨m, hm⟩ : ∃ m, caretFrom ws (dx - w) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        rw [hm] at this ⊢
        simp only [Nat.add_sub_cancel] at this
        simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
        -- dx ≥ w here: otherwise dx - w = 0 and the IH bound forces a zero advance
        have hpos : 0 < ws.getD m 0 := by
          have hlt : m < ws.length := by have := caretFrom_le ws (dx - w); omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hp' _ (List.getElem_mem hlt)
        omega

/-- Negative control: stopping at the first character whose *whole* width passes the click
(no half-width rounding) breaks the nearest-boundary property. -/
def caretFloor : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, dx => if dx < w then 0 else 1 + caretFloor ws (dx - w)

theorem caretFloor_breaks : ¬ (2 * 7 < 2 * (([8] : List Nat).take (caretFloor [8] 7)).sum
    + ([8] : List Nat).getD (caretFloor [8] 7) 0) := by decide

end Nav
