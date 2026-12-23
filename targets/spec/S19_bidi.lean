--@ns VP.Bidi
--@component L-BIDI-REORDER | ladder alternative: bidi (UAX #9) rule L2 visual reordering by embedding levels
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

--@thm revGo_length
theorem revGo_length (k : Nat) (acc xs : List (Nat × Char)) : (revGo k acc xs).length = acc.length + xs.length
--@thm revRuns_length
theorem revRuns_length (k : Nat) (xs : List (Nat × Char)) : (revRuns k xs).length = xs.length
--@thm revRuns_perm
theorem revRuns_perm (k : Nat) (xs : List (Nat × Char)) : (revRuns k xs).Perm xs
--@thm revRuns_low
theorem revRuns_low (k : Nat) (xs : List (Nat × Char)) (h : ∀ p ∈ xs, p.1 < k) : revRuns k xs = xs
--@thm revRuns_all_high
theorem revRuns_all_high (k : Nat) (xs : List (Nat × Char)) (h : ∀ p ∈ xs, k ≤ p.1) : revRuns k xs = xs.reverse
--@thm revRuns_invol
theorem revRuns_invol (k : Nat) (xs : List (Nat × Char)) : revRuns k (revRuns k xs) = xs
--@thm reorder_ltr
theorem reorder_ltr (xs : List (Nat × Char)) (h : ∀ p ∈ xs, p.1 = 0) : reorder xs = xs
--@thm reorder_rtl
theorem reorder_rtl (xs : List (Nat × Char)) (h : ∀ p ∈ xs, p.1 = 1) : reorder xs = xs.reverse
--@thm reorder_length
theorem reorder_length (xs : List (Nat × Char)) : (reorder xs).length = xs.length
--@thm reorder_perm
theorem reorder_perm (xs : List (Nat × Char)) : (reorder xs).Perm xs
--@thm revRuns_append_low
theorem revRuns_append_low (k : Nat) (a b : List (Nat × Char)) (x : Nat × Char) (hx : x.1 < k) :
    revRuns k (a ++ x :: b) = revRuns k a ++ x :: revRuns k b
--@test
def s1 : List (Nat × Char) := [(0,'a'), (1,'x'), (1,'y'), (2,'1'), (2,'2'), (1,'z'), (0,'b')]
#guard (reorder s1).map (·.2) = ['a', 'z', '1', '2', 'y', 'x', 'b']
#guard revRuns 1 (revRuns 1 s1) = s1
#guard reorder [(1,'a'), (1,'b')] = [(1,'b'), (1,'a')]
#guard (List.range 3).all (fun k => (revRuns k s1).length == s1.length)
