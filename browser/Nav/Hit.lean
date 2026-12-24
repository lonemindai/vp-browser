/-! VP-B5: hit-testing, in Lean, with its theorems.

A page is hit-tested against its list of *regions*: one region per laid-out box, in paint
order (a box is painted before its children, and earlier siblings before later ones; see
`Nav.regionsOf`). A region is a rectangle in page coordinates and the link id of the box
(`0` = not inside any `<a href>`). The box painted last among those containing the point is
the topmost one there; `hitTest` returns it.

Theorems (all about the Lean function `hitTest` on any region list and any point):
* `hitTest_contains`: the returned region contains the click point.
* `hitTest_mem`: the returned region is one of the page's regions.
* `hitTest_topmost`: it is the topmost: every region painted after it misses the point.
* `hitTest_none_iff`: `none` exactly when no region contains the point.
* `navTarget_spec`: a click navigates only when the topmost region is a link, and then to
  that link's `href`. -/
namespace Nav

/-- A hit region: page rectangle `[x, x+w) × [y, y+h)` and link id (`0` = no link). -/
structure Region where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  link : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The point lies in the region (left/top edges in, right/bottom edges out). -/
def Region.has (r : Region) (px py : Nat) : Bool :=
  decide (r.x ≤ px) && decide (px < r.x + r.w) && decide (r.y ≤ py) && decide (py < r.y + r.h)

theorem Region.has_iff (r : Region) (px py : Nat) :
    r.has px py = true ↔ r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h := by
  simp [Region.has, and_assoc]

/-- The last region in paint order that contains the point. Structural on the list. -/
def hitTest : List Region → Nat → Nat → Option Region
  | [], _, _ => none
  | r :: rs, px, py =>
    match hitTest rs px py with
    | some r' => some r'
    | none => if r.has px py then some r else none

theorem hitTest_none_iff (rs : List Region) (px py : Nat) :
    hitTest rs px py = none ↔ ∀ r ∈ rs, r.has px py = false := by
  induction rs with
  | nil => simp [hitTest]
  | cons r rs ih =>
    simp only [hitTest, List.mem_cons]
    split
    · rename_i r' h
      constructor
      · intro hc; cases hc
      · intro hall
        have := ih.mpr (fun q hq => hall q (Or.inr hq))
        rw [this] at h; cases h
    · rename_i h
      have hrs := ih.mp h
      by_cases hr : r.has px py = true
      · simp only [hr, ite_true]
        constructor
        · intro hc; cases hc
        · intro hall; have := hall r (Or.inl rfl); rw [hr] at this; cases this
      · have hr' : r.has px py = false := by simpa using hr
        simp only [hr', Bool.false_eq_true, ite_false, true_iff]
        intro q hq
        rcases hq with hq | hq
        · subst hq; exact hr'
        · exact hrs q hq

/-- The returned region contains the click point. -/
theorem hitTest_contains {rs : List Region} {px py : Nat} {r : Region}
    (h : hitTest rs px py = some r) : r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h := by
  induction rs with
  | nil => simp [hitTest] at h
  | cons q qs ih =>
    simp only [hitTest] at h
    split at h
    · rename_i r' h'
      cases h; exact ih h'
    · split at h
      · rename_i hq
        cases h; exact (Region.has_iff _ _ _).mp hq
      · cases h

/-- The returned region is one of the page's regions. -/
theorem hitTest_mem {rs : List Region} {px py : Nat} {r : Region}
    (h : hitTest rs px py = some r) : r ∈ rs := by
  induction rs with
  | nil => simp [hitTest] at h
  | cons q qs ih =>
    simp only [hitTest] at h
    split at h
    · rename_i r' h'
      cases h; exact List.mem_cons_of_mem _ (ih h')
    · split at h
      · cases h; exact List.mem_cons_self
      · cases h

/-- Topmost: the region list splits as `pre ++ r :: post`, and no region of `post` (every
region painted after `r`) contains the point. -/
theorem hitTest_topmost {rs : List Region} {px py : Nat} {r : Region}
    (h : hitTest rs px py = some r) :
    ∃ pre post, rs = pre ++ r :: post ∧ ∀ q ∈ post, q.has px py = false := by
  induction rs with
  | nil => simp [hitTest] at h
  | cons q qs ih =>
    simp only [hitTest] at h
    split at h
    · rename_i r' h'
      cases h
      obtain ⟨pre, post, hs, hp⟩ := ih h'
      exact ⟨q :: pre, post, by simp [hs], hp⟩
    · rename_i hn
      split at h
      · cases h
        exact ⟨[], qs, rfl, (hitTest_none_iff qs px py).mp hn⟩
      · cases h

/-- The click's navigation target: the `href` of the topmost region's link, if it has one. -/
def navTarget (links : Array String) (rs : List Region) (px py : Nat) : Option String :=
  match hitTest rs px py with
  | some r => if r.link = 0 then none else links[r.link - 1]?
  | none => none

/-- A click navigates only through the topmost region at the point, and only when that
region is a link; the target is that link's `href`. -/
theorem navTarget_spec {links : Array String} {rs : List Region} {px py : Nat} {t : String}
    (h : navTarget links rs px py = some t) :
    ∃ r, hitTest rs px py = some r ∧ r.link ≠ 0 ∧ links[r.link - 1]? = some t := by
  unfold navTarget at h
  split at h
  · rename_i r hr
    split at h
    · cases h
    · rename_i hl
      exact ⟨r, hr, hl, h⟩
  · cases h

/-- Negative control: hit-testing by the FIRST region in paint order (the bottommost box at
the point). `hitFirst_not_topmost` shows the topmost property fails for it, so
`hitTest_topmost` is not vacuous. -/
def hitFirst (rs : List Region) (px py : Nat) : Option Region := rs.find? (·.has px py)

theorem hitFirst_not_topmost : ∃ (rs : List Region) (px py : Nat) (r : Region),
    hitFirst rs px py = some r ∧
    ¬ ∃ pre post, rs = pre ++ r :: post ∧ ∀ q ∈ post, q.has px py = false := by
  refine ⟨[⟨0, 0, 10, 10, 0⟩, ⟨0, 0, 5, 5, 1⟩], 1, 1, ⟨0, 0, 10, 10, 0⟩, by decide, ?_⟩
  rintro ⟨pre, post, h, hp⟩
  match pre, h with
  | [], h =>
    simp only [List.nil_append, List.cons.injEq, true_and] at h
    subst h
    have := hp ⟨0, 0, 5, 5, 1⟩ (by simp)
    exact absurd this (by decide)
  | [x], h => simp at h
  | x :: y :: pre', h =>
    have := congrArg List.length h
    simp at this

end Nav
