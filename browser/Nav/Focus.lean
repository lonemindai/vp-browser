import Nav.Inline

/-! VP-B7: keyboard focus on links.

Links are numbered by the engine in document order: `Dom.gen` gives the k-th `<a href>` it
meets in its pre-order walk of the DOM id `k` and stores its `href` at `links[k-1]`
(`Layout/Dom.lean`, the VP-B5 link tag). The focus is `none` or a link id. Tab moves it with
`tabNext`, Shift+Tab with `tabPrev`.

Theorems:
* `tab_iter`: from no focus, the (i+1)-th Tab focuses link i+1, for every i below the number
  of links.
* `focus_order`: **focus order is document order**: the links Tab focuses, pressed 1, 2, …, n
  times from no focus, are `links[0], links[1], …, links[n-1]`, the link table in document
  order; `focus_seq` the same for the ids.
* `tab_wrap`: after the last link, Tab returns to the first.
* `shift_tab_iter`: Shift+Tab from no focus visits the links in reverse document order.
* `tabPrev_tabNext`, `tabNext_tabPrev`: Shift+Tab undoes Tab, and Tab undoes Shift+Tab.
* `focus_ring_contains`: the focus ring of link k encloses every glyph cell (text or image)
  of link k on every line: each such cell lies inside one of link k's focus boxes, and the
  ring is drawn 2 px outside that box (`ringOf`).
* `enter_eq_click`: Enter on focused link k targets exactly the `href` a click whose topmost
  region belongs to link k targets (`navTarget`, VP-B5). -/
namespace Nav
open Layout

/-- Tab: no focus → link 1; link k → link k+1; after the last link (or from an id out of
range) → link 1. `n` = number of links; with no links the focus stays `none`. -/
def tabNext (n : Nat) : Option Nat → Option Nat
  | none => if n = 0 then none else some 1
  | some k => if k < n then some (k + 1) else if n = 0 then none else some 1

/-- Shift+Tab: no focus → the last link; link k → link k-1; before the first link (or from
an id out of range) → the last link. -/
def tabPrev (n : Nat) : Option Nat → Option Nat
  | none => if n = 0 then none else some n
  | some k => if 1 < k ∧ k ≤ n then some (k - 1) else if n = 0 then none else some n

/-- `m` presses of a key whose step is `step`, from focus `f`. Structural on `m`. -/
def presses (step : Option Nat → Option Nat) : Nat → Option Nat → Option Nat
  | 0, f => f
  | m + 1, f => step (presses step m f)

theorem tab_iter {n i : Nat} (hi : i < n) : presses (tabNext n) (i + 1) none = some (i + 1) := by
  induction i with
  | zero =>
    have : n ≠ 0 := by omega
    simp [presses, tabNext, this]
  | succ j ih =>
    have h := ih (by omega)
    have hj : j + 1 < n := by omega
    simp only [presses] at h ⊢
    rw [h]
    simp [tabNext, hj]

/-- The focused link ids, Tab pressed 1, 2, …, n times from no focus. -/
def focusSeq (n : Nat) : List (Option Nat) := (List.range n).map fun i => presses (tabNext n) (i + 1) none

theorem focus_seq (n : Nat) : focusSeq n = (List.range n).map fun i => some (i + 1) := by
  unfold focusSeq
  apply List.map_congr_left
  intro i hi
  exact tab_iter (List.mem_range.mp hi)

/-- **Focus order is document order.** Pressing Tab 1, 2, …, n times from no focus focuses
the links `links[0], …, links[n-1]` in turn: the engine's link table, in document order. -/
theorem focus_order (links : Array String) :
    (List.range links.size).map (fun i => (presses (tabNext links.size) (i + 1) none).bind fun k => links[k - 1]?)
      = links.toList.map some := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [tab_iter h1]
    simp [h1]

theorem tab_wrap {n : Nat} (hn : 0 < n) : tabNext n (some n) = some 1 := by
  have : n ≠ 0 := by omega
  simp [tabNext, this]

theorem shift_tab_iter {n i : Nat} (hi : i < n) : presses (tabPrev n) (i + 1) none = some (n - i) := by
  induction i with
  | zero =>
    have : n ≠ 0 := by omega
    simp [presses, tabPrev, this]
  | succ j ih =>
    have h := ih (by omega)
    simp only [presses] at h ⊢
    rw [h]
    have c1 : 1 < n - j := by omega
    have c2 : n - j ≤ n := by omega
    simp only [tabPrev, c1, c2, and_self, ↓reduceIte, Option.some.injEq]
    omega

theorem tabPrev_tabNext {n k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n) :
    tabPrev n (tabNext n (some k)) = some k := by
  by_cases hk : k < n
  · have c1 : 1 < k + 1 := by omega
    have c2 : k + 1 ≤ n := by omega
    simp only [tabNext, hk, ↓reduceIte, tabPrev, c1, c2, and_self, Option.some.injEq]
    omega
  · have hn : ¬ n = 0 := by omega
    have c1 : ¬ (1 < 1) := by omega
    have e : k = n := by omega
    simp only [tabNext, hk, hn, ↓reduceIte, tabPrev, c1, false_and, Option.some.injEq]
    omega

theorem tabNext_tabPrev {n k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n) :
    tabNext n (tabPrev n (some k)) = some k := by
  by_cases hk : 1 < k
  · have c2 : k - 1 < n := by omega
    simp only [tabPrev, hk, h2, and_self, ↓reduceIte, tabNext, c2, Option.some.injEq]
    omega
  · have hn : ¬ n = 0 := by omega
    have c2 : ¬ n < n := by omega
    simp only [tabPrev, hk, false_and, hn, ↓reduceIte, tabNext, c2, Option.some.injEq]
    omega

/-- The glyph cells (text or image) of link `k` among a line's children. -/
def linkCells (k : Nat) (kids : List LBox) : List Rect :=
  kids.filterMap fun
    | .node (.glyph c) b _ _ => if linkOf c = k then some b else none
    | _ => none

/-- The focus box of link `k` on one box: on a line holding cells of link `k`, their hull. -/
def focusBoxHere (k : Nat) : LBox → Option Rect
  | .node .line _ _ kids =>
    match linkCells k kids with
    | [] => none
    | q :: qs => some (Ed.rect (hull (Ed.ofRect q) qs))
  | _ => none

/-- The focus boxes of link `k`: one per line holding a cell of it, in paint order. -/
def focusBoxes (k : Nat) (root : LBox) : List Rect := (nodes root).filterMap (focusBoxHere k)

theorem hull_inside (q c : Rect) (qs : List Rect) (hc : c ∈ q :: qs) :
    c.inside (Ed.rect (hull (Ed.ofRect q) qs)) := by
  have hh : (hull (Ed.ofRect q) qs).holds c := by
    simp only [List.mem_cons] at hc
    rcases hc with hc | hc
    · subst hc; apply hull_mono; simp [Ed.holds, Ed.ofRect]
    · exact hull_holds _ _ _ hc
  simp only [Ed.rect, Rect.inside]
  simp only [Ed.holds] at hh
  omega

/-- **The focus ring encloses the link.** Every glyph cell of link `k` on every line of the
page lies inside one of link `k`'s focus boxes. -/
theorem focus_ring_contains (k : Nat) (root : LBox) (b c : Rect) (kids : List LBox)
    (hl : LBox.node .line b c kids ∈ nodes root) (col : Nat) (gb gc : Rect) (gk : List LBox)
    (hg : LBox.node (.glyph col) gb gc gk ∈ kids) (hk : linkOf col = k) :
    ∃ r ∈ focusBoxes k root, gb.inside r := by
  have hm : gb ∈ linkCells k kids := by
    unfold linkCells
    rw [List.mem_filterMap]
    exact ⟨_, hg, by simp [hk]⟩
  cases hcs : linkCells k kids with
  | nil => rw [hcs] at hm; cases hm
  | cons q qs =>
    rw [hcs] at hm
    refine ⟨Ed.rect (hull (Ed.ofRect q) qs), ?_, hull_inside q gb qs hm⟩
    unfold focusBoxes
    rw [List.mem_filterMap]
    exact ⟨_, hl, by simp [focusBoxHere, hcs]⟩

/-- Focus ring colour and width. -/
def focusRGB : Nat := 0xff00ff
def ringW : Nat := 2

/-- The ring of a focus box: four bands of width `ringW` just outside the box (clamped at the
page's left and top edges), in `focusRGB`. -/
def ringOf (r : Rect) : List DItem :=
  let l := r.x - ringW
  let t := r.y - ringW
  let rr := r.x + r.w + ringW
  let bb := r.y + r.h + ringW
  [.rect l t (rr - l) ringW focusRGB, .rect l (bb - ringW) (rr - l) ringW focusRGB,
   .rect l t ringW (bb - t) focusRGB, .rect (rr - ringW) t ringW (bb - t) focusRGB]

/-- The ring's outer edge encloses the box (the ring surrounds what it marks). -/
theorem ringOf_outer (r : Rect) :
    r.inside ⟨r.x - ringW, r.y - ringW, r.x + r.w + ringW - (r.x - ringW),
      r.y + r.h + ringW - (r.y - ringW)⟩ := by
  simp only [Rect.inside, ringW]
  omega

/-- The display items of link `k`'s focus ring (`none`: no ring), painted after the page. -/
def ringItems (boxes : Array (List Rect)) : Option Nat → List DItem
  | none => []
  | some k => (boxes.getD (k - 1) []).flatMap ringOf

/-- Enter's target: the focused link's `href`. -/
def enterTarget (links : Array String) : Option Nat → Option String
  | none => none
  | some k => if k = 0 then none else links[k - 1]?

/-- **Enter targets what a click targets.** If the topmost region at a click point belongs to
link `k`, the click's target (`navTarget`) is Enter's target with link `k` focused. -/
theorem enter_eq_click {links : Array String} {rs : List Region} {px py : Nat} {r : Region}
    (hr : hitTest rs px py = some r) :
    navTarget links rs px py = enterTarget links (some r.link) := by
  simp [navTarget, hr, enterTarget]

end Nav
