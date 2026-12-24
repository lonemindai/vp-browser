import RB
/-! NEGATIVE CONTROL (must be REJECTED). `insBad` keeps the OLD value when the key is
already present. The lookup-after-insert proof script of `find_ins` is copied with only the names changed (ins -> insBad; lemmas forallT_insBad, bst_insBad, find_insBad). -/
namespace VRB
open Color Tree
variable {α : Type u}
def insBad (x : Nat) (vx : α) : Tree α → Tree α
  | leaf => node red leaf x vx leaf
  | node c l k v r =>
      if x < k then balL c (insBad x vx l) k v r
      else if k < x then balR c l k v (insBad x vx r)
      else node c l k v r

theorem forallT_insBad {P : Nat → α → Prop} {x : Nat} {vx : α} (hx : P x vx) :
    ∀ {t : Tree α}, ForallT P t → ForallT P (insBad x vx t)
  | leaf, _ => ⟨hx, trivial, trivial⟩
  | node c l k v r, ⟨hk, hl, hr⟩ => by
    unfold insBad
    split
    · exact forallT_balL.2 ⟨hk, forallT_insBad hx hl, hr⟩
    · split
      · exact forallT_balR.2 ⟨hk, hl, forallT_insBad hx hr⟩
      · exact ⟨hk, hl, hr⟩

theorem bst_insBad {x : Nat} {vx : α} : ∀ {t : Tree α}, BST t → BST (insBad x vx t)
  | leaf, _ => BST.node trivial trivial BST.leaf BST.leaf
  | node c l k v r, h => by
    rw [bst_node_iff] at h
    obtain ⟨hl, hr, bl, br⟩ := h
    unfold insBad
    split
    · exact bst_balL (forallT_insBad (P := fun x _ => x < k) ‹x < k› hl) hr (bst_insBad bl) br
    · split
      · exact bst_balR hl (forallT_insBad (P := fun x _ => k < x) ‹k < x› hr) bl (bst_insBad br)
      · exact BST.node hl hr bl br

theorem find_insBad {x : Nat} {vx : α} {y : Nat} :
    ∀ {t : Tree α}, BST t → find? (insBad x vx t) y = if y = x then some vx else find? t y
  | leaf, _ => by
    simp only [insBad, find?]
    repeat' split
    all_goals first | rfl | omega
  | node c l k v r, h => by
    have h' := h
    rw [bst_node_iff] at h'
    obtain ⟨hl, hr, bl, br⟩ := h'
    unfold insBad
    split
    · rw [find_balL (forallT_insBad (P := fun x _ => x < k) ‹x < k› hl) (bst_insBad bl)]
      simp only [find?]
      rw [find_insBad bl]
      repeat' split
      all_goals first | rfl | omega
    · split
      · rw [find_balR (forallT_insBad (P := fun x _ => k < x) ‹k < x› hr) (bst_insBad br)]
        simp only [find?]
        rw [find_insBad br]
        repeat' split
        all_goals first | rfl | omega
      · simp only [find?]
        repeat' split
        all_goals first | rfl | omega
end VRB
