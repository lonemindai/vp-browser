/-!
# VP-L2: a red-black tree in pure Lean 4 (core only, no Mathlib)

Okasaki-style insertion, split into a left and a right balance function.
Keys are `Nat`; values are any type `α`.
-/

namespace VRB

inductive Color where
  | red
  | black
  deriving DecidableEq, Repr

inductive Tree (α : Type u) where
  | leaf : Tree α
  | node : Color → Tree α → Nat → α → Tree α → Tree α
  deriving Repr

open Color Tree

variable {α : Type u}

/-- Lookup: follow the search path by key comparison. -/
def find? : Tree α → Nat → Option α
  | leaf, _ => none
  | node _ l k v r, x => if x < k then find? l x else if k < x then find? r x else some v

/-- Rebalance after an insertion into the left child. -/
def balL : Color → Tree α → Nat → α → Tree α → Tree α
  | black, node red (node red a xk xv b) yk yv c, zk, zv, d =>
      node red (node black a xk xv b) yk yv (node black c zk zv d)
  | black, node red a xk xv (node red b yk yv c), zk, zv, d =>
      node red (node black a xk xv b) yk yv (node black c zk zv d)
  | c, l, k, v, r => node c l k v r

/-- Rebalance after an insertion into the right child. -/
def balR : Color → Tree α → Nat → α → Tree α → Tree α
  | black, a, xk, xv, node red (node red b yk yv c) zk zv d =>
      node red (node black a xk xv b) yk yv (node black c zk zv d)
  | black, a, xk, xv, node red b yk yv (node red c zk zv d) =>
      node red (node black a xk xv b) yk yv (node black c zk zv d)
  | c, l, k, v, r => node c l k v r

/-- Insertion below the root (may leave a red root with a red child). -/
def ins (x : Nat) (vx : α) : Tree α → Tree α
  | leaf => node red leaf x vx leaf
  | node c l k v r =>
      if x < k then balL c (ins x vx l) k v r
      else if k < x then balR c l k v (ins x vx r)
      else node c l x vx r

def blacken : Tree α → Tree α
  | leaf => leaf
  | node _ l k v r => node black l k v r

/-- Insert (or overwrite) key `x` with value `vx`. -/
def insert (t : Tree α) (x : Nat) (vx : α) : Tree α := blacken (ins x vx t)

def empty : Tree α := leaf

def size : Tree α → Nat
  | leaf => 0
  | node _ l _ _ r => size l + 1 + size r

def height : Tree α → Nat
  | leaf => 0
  | node _ l _ _ r => max (height l) (height r) + 1

/-! ## Invariants -/

/-- `RB t c n`: `t` is a valid red-black tree of black-height `n` when placed under
a parent of colour `c` (a red node is allowed only under a black parent; the
children of a red node are therefore checked in context `red`). Context `red`
at the root forces a black root. -/
inductive RB : Tree α → Color → Nat → Prop where
  | leaf (c : Color) : RB leaf c 0
  | red {l r : Tree α} {k : Nat} {v : α} {n : Nat} :
      RB l red n → RB r red n → RB (node red l k v r) black n
  | black {l r : Tree α} {k : Nat} {v : α} {n : Nat} (c : Color) :
      RB l black n → RB r black n → RB (node black l k v r) c (n + 1)

/-- One red-red violation allowed at the root (the state `ins` may leave). -/
inductive NearlyRB : Tree α → Nat → Prop where
  | red {l r : Tree α} {k : Nat} {v : α} {n : Nat} :
      RB l black n → RB r black n → NearlyRB (node red l k v r) n
  | black {l r : Tree α} {k : Nat} {v : α} {n : Nat} :
      RB l black n → RB r black n → NearlyRB (node black l k v r) (n + 1)

/-- Every key/value in the tree satisfies `P`. -/
def ForallT (P : Nat → α → Prop) : Tree α → Prop
  | leaf => True
  | node _ l k v r => P k v ∧ ForallT P l ∧ ForallT P r

/-- Binary-search-tree order: left keys `<` node key `<` right keys. -/
inductive BST : Tree α → Prop where
  | leaf : BST leaf
  | node {c : Color} {l r : Tree α} {k : Nat} {v : α} :
      ForallT (fun x _ => x < k) l → ForallT (fun x _ => k < x) r →
      BST l → BST r → BST (node c l k v r)

/-- The red-black invariant: black root, no red node with a red child, equal
black height on every root-to-leaf path. -/
def IsRB (t : Tree α) : Prop := ∃ n, RB t red n

/-- The full well-formedness invariant of the structure. -/
def WF (t : Tree α) : Prop := IsRB t ∧ BST t

end VRB
