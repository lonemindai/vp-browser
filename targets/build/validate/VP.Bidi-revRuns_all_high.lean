namespace VP.Bidi

/-- Reverse every maximal run of items whose level is ≥ k: `acc` holds the current high run, already reversed. -/
def revGo (k : Nat) : List (Nat × Char) → List (Nat × Char) → List (Nat × Char)
  | acc, [] => acc
  | acc, x :: xs => if k ≤ x.1 then revGo k (x :: acc) xs else acc ++ x :: revGo k [] xs

def revRuns (k : Nat) (xs : List (Nat × Char)) : List (Nat × Char) := revGo k [] xs

def maxLevel (xs : List (Nat × Char)) : Nat := (xs.map (·.1)).foldl max 0

/-- L2: from the highest level down to 1, reverse each run at or above that level. -/
def reorderFrom : Nat → List (Nat × Char) → List (Nat × Char)
  | 0, xs => xs
  | k + 1, xs => reorderFrom k (revRuns (k + 1) xs)

def reorder (xs : List (Nat × Char)) : List (Nat × Char) := reorderFrom (maxLevel xs) xs


theorem revRuns_all_high (k : Nat) (xs : List (Nat × Char)) (h : ∀ p ∈ xs, k ≤ p.1) : revRuns k xs = xs.reverse :=
  by sorry

end VP.Bidi
