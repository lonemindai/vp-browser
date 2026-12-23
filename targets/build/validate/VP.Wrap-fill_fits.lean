namespace VP.Wrap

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


theorem fill_fits (max : Nat) (cur ws : List W) (hc : width cur ≤ max ∨ cur.length ≤ 1) :
    ∀ l ∈ fill max cur ws, width l ≤ max ∨ l.length = 1 :=
  by sorry

end VP.Wrap
