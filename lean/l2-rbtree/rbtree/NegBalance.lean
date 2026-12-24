import RB
/-! NEGATIVE CONTROL (must be REJECTED). `balLBad` is `balL` with one colour bug in the
first rotation: the new left child is left red. The proof script of `rb_balL` is copied with only the names changed (balL -> balLBad, rb_balL -> rb_balLBad, and the unfold target). -/
namespace VRB
open Color Tree
variable {α : Type u}
def balLBad : Color → Tree α → Nat → α → Tree α → Tree α
  | black, node red (node red a xk xv b) yk yv c, zk, zv, d =>
      node red (node red a xk xv b) yk yv (node black c zk zv d)
  | black, node red a xk xv (node red b yk yv c), zk, zv, d =>
      node red (node black a xk xv b) yk yv (node black c zk zv d)
  | c, l, k, v, r => node c l k v r

theorem rb_balLBad {l r : Tree α} {k : Nat} {v : α} {n : Nat}
    (hl : NearlyRB l n) (hr : RB r black n) : RB (balLBad black l k v r) black (n + 1) := by
  unfold balLBad
  split
  · cases hl with
    | red ha hc =>
      cases ha with
      | red ha' hb' => exact RB.red (RB.black _ (rb_weaken ha') (rb_weaken hb')) (RB.black _ hc hr)
  · cases hl with
    | red ha hc =>
      cases hc with
      | red hb' hc' => exact RB.red (RB.black _ ha (rb_weaken hb')) (RB.black _ (rb_weaken hc') hr)
  · rename_i h1 h2
    cases hl with
    | @red a b xk xv m ha hb =>
      refine RB.black _ (RB.red (rb_strengthen ha ?_) (rb_strengthen hb ?_)) hr
      · intro a' xk' xv' b' he; subst he; exact h1 _ _ _ _ _ _ _ rfl rfl
      · intro a' xk' xv' b' he; subst he; exact h2 _ _ _ _ _ _ _ rfl rfl
    | black ha hb => exact RB.black _ (RB.black _ ha hb) hr
end VRB
