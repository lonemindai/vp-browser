import RB.Basic

/-!
# VP-L2 proofs: the red-black invariant and BST order are preserved by `insert`;
lookup after insert returns the inserted value; lookup of another key is unchanged.
-/

namespace VRB
open Color Tree

variable {α : Type u}

/-! ## Order (BST) -/

theorem forallT_imp {P Q : Nat → α → Prop} (h : ∀ x v, P x v → Q x v) :
    ∀ {t : Tree α}, ForallT P t → ForallT Q t
  | leaf, _ => trivial
  | node _ _ _ _ _, ⟨hk, hl, hr⟩ => ⟨h _ _ hk, forallT_imp h hl, forallT_imp h hr⟩

theorem forallT_lt_mono {a b : Nat} {t : Tree α} (hab : a ≤ b)
    (h : ForallT (fun x _ => x < a) t) : ForallT (fun x _ => x < b) t :=
  forallT_imp (fun _ _ h' => Nat.lt_of_lt_of_le h' hab) h

theorem forallT_gt_mono {a b : Nat} {t : Tree α} (hab : b ≤ a)
    (h : ForallT (fun x _ => a < x) t) : ForallT (fun x _ => b < x) t :=
  forallT_imp (fun _ _ h' => Nat.lt_of_le_of_lt hab h') h

theorem bst_node_iff {c : Color} {l r : Tree α} {k : Nat} {v : α} :
    BST (node c l k v r) ↔
      ForallT (fun x _ => x < k) l ∧ ForallT (fun x _ => k < x) r ∧ BST l ∧ BST r :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩, fun ⟨a, b, c, d⟩ => BST.node a b c d⟩

theorem forallT_balL {P : Nat → α → Prop} {c : Color} {l r : Tree α} {k : Nat} {v : α} :
    ForallT P (balL c l k v r) ↔ ForallT P (node c l k v r) := by
  unfold balL
  split <;> simp only [ForallT] <;> (constructor <;> intro h <;> simp_all)

theorem forallT_balR {P : Nat → α → Prop} {c : Color} {l r : Tree α} {k : Nat} {v : α} :
    ForallT P (balR c l k v r) ↔ ForallT P (node c l k v r) := by
  unfold balR
  split <;> simp only [ForallT] <;> (constructor <;> intro h <;> simp_all)

theorem bst_balL {c : Color} {l r : Tree α} {k : Nat} {v : α}
    (hl : ForallT (fun x _ => x < k) l) (hr : ForallT (fun x _ => k < x) r)
    (bl : BST l) (br : BST r) : BST (balL c l k v r) := by
  unfold balL
  split
  · revert hl hr bl br; simp only [bst_node_iff, ForallT, and_imp]; intros
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | omega |
      solve_by_elim [forallT_lt_mono, forallT_gt_mono, Nat.le_of_lt])
  · revert hl hr bl br; simp only [bst_node_iff, ForallT, and_imp]; intros
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | omega |
      solve_by_elim [forallT_lt_mono, forallT_gt_mono, Nat.le_of_lt])
  · exact BST.node hl hr bl br

theorem bst_balR {c : Color} {l r : Tree α} {k : Nat} {v : α}
    (hl : ForallT (fun x _ => x < k) l) (hr : ForallT (fun x _ => k < x) r)
    (bl : BST l) (br : BST r) : BST (balR c l k v r) := by
  unfold balR
  split
  · revert hl hr bl br; simp only [bst_node_iff, ForallT, and_imp]; intros
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | omega |
      solve_by_elim [forallT_lt_mono, forallT_gt_mono, Nat.le_of_lt])
  · revert hl hr bl br; simp only [bst_node_iff, ForallT, and_imp]; intros
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | omega |
      solve_by_elim [forallT_lt_mono, forallT_gt_mono, Nat.le_of_lt])
  · exact BST.node hl hr bl br

theorem forallT_ins {P : Nat → α → Prop} {x : Nat} {vx : α} (hx : P x vx) :
    ∀ {t : Tree α}, ForallT P t → ForallT P (ins x vx t)
  | leaf, _ => ⟨hx, trivial, trivial⟩
  | node c l k v r, ⟨hk, hl, hr⟩ => by
    unfold ins
    split
    · exact forallT_balL.2 ⟨hk, forallT_ins hx hl, hr⟩
    · split
      · exact forallT_balR.2 ⟨hk, hl, forallT_ins hx hr⟩
      · exact ⟨hx, hl, hr⟩

theorem bst_ins {x : Nat} {vx : α} : ∀ {t : Tree α}, BST t → BST (ins x vx t)
  | leaf, _ => BST.node trivial trivial BST.leaf BST.leaf
  | node c l k v r, h => by
    rw [bst_node_iff] at h
    obtain ⟨hl, hr, bl, br⟩ := h
    unfold ins
    split
    · exact bst_balL (forallT_ins (P := fun x _ => x < k) ‹x < k› hl) hr (bst_ins bl) br
    · split
      · exact bst_balR hl (forallT_ins (P := fun x _ => k < x) ‹k < x› hr) bl (bst_ins br)
      · have : x = k := by omega
        subst this
        exact BST.node hl hr bl br

theorem bst_blacken {t : Tree α} (h : BST t) : BST (blacken t) := by
  cases h with
  | leaf => exact BST.leaf
  | node a b c d => exact BST.node a b c d

/-- **Order preserved.** `insert` keeps the binary-search-tree order. -/
theorem bst_insert {t : Tree α} {x : Nat} {vx : α} (h : BST t) : BST (insert t x vx) :=
  bst_blacken (bst_ins h)

/-! ## Lookup -/

theorem find_balL {c : Color} {l r : Tree α} {k : Nat} {v : α} {y : Nat}
    (hl : ForallT (fun x _ => x < k) l) (bl : BST l) :
    find? (balL c l k v r) y = find? (node c l k v r) y := by
  unfold balL
  split
  · revert hl bl; simp only [bst_node_iff, ForallT, and_imp]; intros
    simp only [find?]
    repeat' split
    all_goals first | rfl | omega
  · revert hl bl; simp only [bst_node_iff, ForallT, and_imp]; intros
    simp only [find?]
    repeat' split
    all_goals first | rfl | omega
  · rfl

theorem find_balR {c : Color} {l r : Tree α} {k : Nat} {v : α} {y : Nat}
    (hr : ForallT (fun x _ => k < x) r) (br : BST r) :
    find? (balR c l k v r) y = find? (node c l k v r) y := by
  unfold balR
  split
  · revert hr br; simp only [bst_node_iff, ForallT, and_imp]; intros
    simp only [find?]
    repeat' split
    all_goals first | rfl | omega
  · revert hr br; simp only [bst_node_iff, ForallT, and_imp]; intros
    simp only [find?]
    repeat' split
    all_goals first | rfl | omega
  · rfl

theorem find_ins {x : Nat} {vx : α} {y : Nat} :
    ∀ {t : Tree α}, BST t → find? (ins x vx t) y = if y = x then some vx else find? t y
  | leaf, _ => by
    simp only [ins, find?]
    repeat' split
    all_goals first | rfl | omega
  | node c l k v r, h => by
    have h' := h
    rw [bst_node_iff] at h'
    obtain ⟨hl, hr, bl, br⟩ := h'
    unfold ins
    split
    · rw [find_balL (forallT_ins (P := fun x _ => x < k) ‹x < k› hl) (bst_ins bl)]
      simp only [find?]
      rw [find_ins bl]
      repeat' split
      all_goals first | rfl | omega
    · split
      · rw [find_balR (forallT_ins (P := fun x _ => k < x) ‹k < x› hr) (bst_ins br)]
        simp only [find?]
        rw [find_ins br]
        repeat' split
        all_goals first | rfl | omega
      · simp only [find?]
        repeat' split
        all_goals first | rfl | omega

theorem find_blacken {t : Tree α} {y : Nat} : find? (blacken t) y = find? t y := by
  cases t <;> rfl

/-- Lookup after insert, general form. -/
theorem find_insert {t : Tree α} {x : Nat} {vx : α} {y : Nat} (h : BST t) :
    find? (insert t x vx) y = if y = x then some vx else find? t y := by
  unfold insert
  rw [find_blacken, find_ins h]

/-- **Lookup after insert returns the inserted value.** -/
theorem find_insert_self {t : Tree α} {k : Nat} {v : α} (h : BST t) :
    find? (insert t k v) k = some v := by
  rw [find_insert h]; simp

/-- **Lookup of another key is unchanged by insert.** -/
theorem find_insert_ne {t : Tree α} {k k' : Nat} {v : α} (h : BST t) (hne : k' ≠ k) :
    find? (insert t k v) k' = find? t k' := by
  rw [find_insert h]; simp [hne]

/-! ## Red-black balance invariant -/

/-- A tree valid under a red parent is valid under a black parent. -/
theorem rb_weaken {t : Tree α} {n : Nat} (h : RB t red n) : RB t black n := by
  cases h with
  | leaf => exact RB.leaf _
  | black _ hl hr => exact RB.black _ hl hr

/-- A tree valid under a black parent whose root is not red is valid under a red parent. -/
theorem rb_strengthen {t : Tree α} {n : Nat} (h : RB t black n)
    (hnr : ∀ l k v r, t ≠ node red l k v r) : RB t red n := by
  cases h with
  | leaf => exact RB.leaf _
  | red _ _ => exact absurd rfl (hnr _ _ _ _)
  | black _ hl hr => exact RB.black _ hl hr

theorem nearly_of_rb_succ {t : Tree α} {n : Nat} (h : RB t black (n + 1)) : NearlyRB t (n + 1) := by
  cases h with
  | red hl hr => exact NearlyRB.red (rb_weaken hl) (rb_weaken hr)
  | black _ hl hr => exact NearlyRB.black hl hr

theorem balL_red {l r : Tree α} {k : Nat} {v : α} : balL red l k v r = node red l k v r := by
  unfold balL; split <;> simp_all

theorem balR_red {l r : Tree α} {k : Nat} {v : α} : balR red l k v r = node red l k v r := by
  unfold balR; split <;> simp_all

theorem rb_balL {l r : Tree α} {k : Nat} {v : α} {n : Nat}
    (hl : NearlyRB l n) (hr : RB r black n) : RB (balL black l k v r) black (n + 1) := by
  unfold balL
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

theorem rb_balR {l r : Tree α} {k : Nat} {v : α} {n : Nat}
    (hl : RB l black n) (hr : NearlyRB r n) : RB (balR black l k v r) black (n + 1) := by
  unfold balR
  split
  · cases hr with
    | red hb hd =>
      cases hb with
      | red hb' hc' => exact RB.red (RB.black _ hl (rb_weaken hb')) (RB.black _ (rb_weaken hc') hd)
  · cases hr with
    | red hb hc =>
      cases hc with
      | red hc' hd' => exact RB.red (RB.black _ hl hb) (RB.black _ (rb_weaken hc') (rb_weaken hd'))
  · rename_i h1 h2
    cases hr with
    | @red a b xk xv m ha hb =>
      refine RB.black _ hl (RB.red (rb_strengthen ha ?_) (rb_strengthen hb ?_))
      · intro a' xk' xv' b' he; subst he; exact h1 _ _ _ _ _ _ _ rfl rfl
      · intro a' xk' xv' b' he; subst he; exact h2 _ _ _ _ _ _ _ rfl rfl
    | black ha hb => exact RB.black _ hl (RB.black _ ha hb)

/-- `ins` under a black parent leaves at most one red-red violation at the root;
under a red parent (so the tree has a black root) it gives a valid tree for a black parent. -/
theorem rb_ins {x : Nat} {vx : α} : ∀ {t : Tree α} {n : Nat},
    (RB t black n → NearlyRB (ins x vx t) n) ∧ (RB t red n → RB (ins x vx t) black n)
  | leaf, n => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h; exact NearlyRB.red (RB.leaf _) (RB.leaf _)
    · cases h; exact RB.red (RB.leaf _) (RB.leaf _)
  | node red l k v r, n => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | red hl hr =>
        unfold ins
        split
        · rw [balL_red]; exact NearlyRB.red (rb_ins.2 hl) (rb_weaken hr)
        · split
          · rw [balR_red]; exact NearlyRB.red (rb_weaken hl) (rb_ins.2 hr)
          · exact NearlyRB.red (rb_weaken hl) (rb_weaken hr)
    · cases h
  | node black l k v r, n => by
    have key : ∀ {c : Color}, RB (node black l k v r) c n → RB (ins x vx (node black l k v r)) black n := by
      intro c h
      cases h with
      | black _ hl hr =>
        unfold ins
        split
        · exact rb_balL (rb_ins.1 hl) hr
        · split
          · exact rb_balR hl (rb_ins.1 hr)
          · exact RB.black _ hl hr
    refine ⟨fun h => ?_, fun h => key h⟩
    cases h with
    | black _ _ _ => exact nearly_of_rb_succ (key (RB.black black ‹_› ‹_›))

theorem rb_blacken {t : Tree α} {n : Nat} (h : RB t black n) : ∃ m, RB (blacken t) red m := by
  cases h with
  | leaf => exact ⟨0, RB.leaf _⟩
  | red hl hr => exact ⟨_, RB.black _ (rb_weaken hl) (rb_weaken hr)⟩
  | black _ hl hr => exact ⟨_, RB.black _ hl hr⟩

/-- **Balance preserved.** `insert` keeps the red-black invariant
(black root, no red node with a red child, equal black height on all paths). -/
theorem isRB_insert {t : Tree α} {x : Nat} {vx : α} (h : IsRB t) : IsRB (insert t x vx) := by
  obtain ⟨n, hn⟩ := h
  exact rb_blacken (rb_ins.2 hn)

theorem wf_empty : WF (empty : Tree α) := ⟨⟨0, RB.leaf _⟩, BST.leaf⟩

/-- **The structure's full invariant (balance + order) is preserved by insert.** -/
theorem wf_insert {t : Tree α} {x : Nat} {vx : α} (h : WF t) : WF (insert t x vx) :=
  ⟨isRB_insert h.1, bst_insert h.2⟩

/-! ## What balance buys: logarithmic height -/

theorem height_le_of_rb {t : Tree α} {c : Color} {n : Nat} (h : RB t c n) :
    height t ≤ 2 * n + (if c = black then 1 else 0) := by
  induction h with
  | leaf c => simp [height]
  | red _ _ ihl ihr => simp only [height] at *; simp at ihl ihr ⊢; omega
  | black c _ _ ihl ihr =>
    simp only [height] at *; simp at ihl ihr; split <;> omega

theorem pow_le_size_of_rb {t : Tree α} {c : Color} {n : Nat} (h : RB t c n) :
    2 ^ n ≤ size t + 1 := by
  induction h with
  | leaf c => simp [size]
  | red _ _ ihl ihr => simp only [size]; omega
  | black c _ _ ihl ihr => simp only [size]; rw [Nat.pow_succ]; omega

/-- **Balance, quantitatively.** A red-black tree has height at most `2n` where
`2^n ≤ size + 1`, i.e. height ≤ 2·log₂(size + 1). -/
theorem height_log {t : Tree α} (h : IsRB t) :
    ∃ n, height t ≤ 2 * n ∧ 2 ^ n ≤ size t + 1 := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_, pow_le_size_of_rb hn⟩
  have := height_le_of_rb hn
  simp at this
  exact this

end VRB
