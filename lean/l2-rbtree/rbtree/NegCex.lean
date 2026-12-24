import RB
/-! COUNTEREXAMPLES (must be ACCEPTED): the two negative-control statements are false,
so their rejection is the kernel refusing a false claim, not a broken script. -/
namespace VRB
open Color Tree
variable {α : Type u}
def balLBad : Color → Tree α → Nat → α → Tree α → Tree α
  | black, node red (node red a xk xv b) yk yv c, zk, zv, d =>
      node red (node red a xk xv b) yk yv (node black c zk zv d)
  | black, node red a xk xv (node red b yk yv c), zk, zv, d =>
      node red (node black a xk xv b) yk yv (node black c zk zv d)
  | c, l, k, v, r => node c l k v r

def insBad (x : Nat) (vx : α) : Tree α → Tree α
  | leaf => node red leaf x vx leaf
  | node c l k v r =>
      if x < k then balL c (insBad x vx l) k v r
      else if k < x then balR c l k v (insBad x vx r)
      else node c l k v r


/-- `rb_balLBad`'s statement fails at l = red(red(leaf,0,leaf),1,leaf), r = leaf, n = 0. -/
theorem rb_balLBad_false :
    ¬ (∀ (l r : Tree Unit) (k : Nat) (v : Unit) (n : Nat),
        NearlyRB l n → RB r black n → RB (balLBad black l k v r) black (n + 1)) := by
  intro h
  have hl : NearlyRB (node red (node red leaf 0 () leaf) 1 () leaf : Tree Unit) 0 :=
    NearlyRB.red (RB.red (RB.leaf _) (RB.leaf _)) (RB.leaf _)
  have := h _ leaf 2 () 0 hl (RB.leaf _)
  simp only [balLBad] at this
  cases this with
  | red h1 _ => cases h1

/-- `find_insBad`'s statement fails: overwrite key 0 (value 1) with value 2, lookup gives 1. -/
theorem find_insBad_false :
    ¬ (∀ (x : Nat) (vx : Nat) (y : Nat) (t : Tree Nat), BST t →
        find? (insBad x vx t) y = if y = x then some vx else find? t y) := by
  intro h
  have hb : BST (node black leaf 0 1 leaf : Tree Nat) := BST.node trivial trivial BST.leaf BST.leaf
  have := h 0 2 0 _ hb
  simp [insBad, find?] at this
end VRB
#print axioms VRB.rb_balLBad_false
#print axioms VRB.find_insBad_false
