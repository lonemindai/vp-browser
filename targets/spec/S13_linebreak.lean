--@ns VP.Wrap
--@component L-UAX14-WRAP | ladder alternative: line breaking (break opportunities, greedy fill, no lost or reordered words)
/-- A word: its advance width and whether a line may break after it (UAX #14 break opportunity, simplified). -/
structure W where
  w : Nat
  brk : Bool
  deriving DecidableEq, Repr

def width (l : List W) : Nat := (l.map (·.w)).sum

/-- Greedy fill: keep adding words to the line while it fits in `max`; a word wider than `max` sits alone. -/
def fill (max : Nat) : List W → List W → List (List W)
  | cur, [] => if cur = [] then [] else [cur.reverse]
  | cur, x :: xs =>
    if cur = [] then fill max [x] xs
    else if width cur + x.w ≤ max then fill max (x :: cur) xs
    else cur.reverse :: fill max [x] xs

def wrap (max : Nat) (ws : List W) : List (List W) := fill max [] ws

/-- Break opportunities: split after every word whose `brk` is set (unbreakable runs stay together). -/
def runs : List W → List (List W)
  | [] => []
  | x :: xs =>
    match runs xs with
    | r :: rs => if x.brk then [x] :: r :: rs else (x :: r) :: rs
    | [] => [[x]]

--@thm width_append
theorem width_append (a b : List W) : width (a ++ b) = width a + width b
--@thm width_reverse
theorem width_reverse (a : List W) : width a.reverse = width a
--@thm wrap_nil
theorem wrap_nil (max : Nat) : wrap max [] = []
--@thm fill_flatten
theorem fill_flatten (max : Nat) (cur ws : List W) : (fill max cur ws).flatten = cur.reverse ++ ws
--@thm wrap_flatten
theorem wrap_flatten (max : Nat) (ws : List W) : (wrap max ws).flatten = ws
--@thm wrap_ne_nil
theorem wrap_ne_nil (max : Nat) (ws : List W) : ∀ l ∈ wrap max ws, l ≠ []
--@thm fill_fits
theorem fill_fits (max : Nat) (cur ws : List W) (hc : width cur ≤ max ∨ cur.length ≤ 1) :
    ∀ l ∈ fill max cur ws, width l ≤ max ∨ l.length = 1
--@thm wrap_fits
theorem wrap_fits (max : Nat) (ws : List W) : ∀ l ∈ wrap max ws, width l ≤ max ∨ l.length = 1
--@thm wrap_length_le
theorem wrap_length_le (max : Nat) (ws : List W) : (wrap max ws).length ≤ ws.length
--@thm wrap_one_line
theorem wrap_one_line (max : Nat) (ws : List W) (h : width ws ≤ max) (hn : ws ≠ []) : wrap max ws = [ws]
--@thm runs_flatten
theorem runs_flatten (ws : List W) : (runs ws).flatten = ws
--@thm runs_ne_nil
theorem runs_ne_nil (ws : List W) : ∀ r ∈ runs ws, r ≠ []
--@thm runs_no_inner_break
theorem runs_no_inner_break (ws : List W) : ∀ r ∈ runs ws, ∀ x ∈ r.dropLast, x.brk = false
--@test
def ws5 : List W := [⟨3, true⟩, ⟨4, true⟩, ⟨2, false⟩, ⟨9, true⟩, ⟨1, true⟩]
#guard wrap 7 ws5 = [[⟨3, true⟩, ⟨4, true⟩], [⟨2, false⟩], [⟨9, true⟩], [⟨1, true⟩]]
#guard (wrap 7 ws5).flatten = ws5
#guard runs ws5 = [[⟨3, true⟩], [⟨4, true⟩], [⟨2, false⟩, ⟨9, true⟩], [⟨1, true⟩]]
#guard (List.range 12).all (fun m => (wrap m ws5).all (fun l => decide (width l ≤ m) || l.length == 1))
#guard (List.range 12).all (fun m => (wrap m ws5).length ≤ ws5.length)
