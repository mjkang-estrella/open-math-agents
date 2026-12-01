import OMAStatements.S_mo_131787

namespace OMA.X_mo_131787

def Closed {α : Type} [SemilatticeInf α] (C : Finset α) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ⊓ b ∈ C

lemma key {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hch : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x))
    (C : Finset α) (hC : Closed C) (hne : C.Nonempty) (x : α) :
    ∃ C' : Finset α, insert x C ⊆ C' ∧ Closed C' ∧ C'.card ≤ C.card + 2 := by
  have hcmp : ∀ z a b : α, a ≤ z → b ≤ z → a ≤ b ∨ b ≤ a := by
    intro z a b ha hb
    by_cases hab : a = b
    · exact Or.inl hab.le
    · exact hch z ha hb hab
  obtain ⟨m, hmI, hmax⟩ := Finset.exists_maximal (hne.image (fun t => x ⊓ t))
  obtain ⟨ts, hts, rfl⟩ := Finset.mem_image.mp hmI
  -- every x ⊓ t is ≤ m
  have hle : ∀ t ∈ C, x ⊓ t ≤ x ⊓ ts := by
    intro t ht
    rcases hcmp x (x ⊓ t) (x ⊓ ts) inf_le_left inf_le_left with h | h
    · exact h
    · exact hmax (Finset.mem_image_of_mem _ ht) h
  have L : ∀ t ∈ C, x ⊓ t ∈ C ∨ x ⊓ t = x ⊓ ts := by
    intro t ht
    by_cases heq : x ⊓ t = x ⊓ ts
    · exact Or.inr heq
    left
    have hlt : x ⊓ t < x ⊓ ts := lt_of_le_of_ne (hle t ht) heq
    have e : x ⊓ t = t ⊓ ts := by
      apply le_antisymm
      · exact le_inf inf_le_right (hlt.le.trans inf_le_right)
      · rcases hcmp ts (x ⊓ ts) (t ⊓ ts) inf_le_right inf_le_right with h | h
        · exfalso
          have : x ⊓ ts ≤ x ⊓ t := le_inf inf_le_left (h.trans inf_le_left)
          exact absurd hlt (not_lt_of_ge this)
        · exact le_inf (h.trans inf_le_left) inf_le_left
    rw [e]; exact hC t ht ts hts
  refine ⟨insert x (insert (x ⊓ ts) C), ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  · -- closedness
    have hxc : ∀ c ∈ insert x (insert (x ⊓ ts) C), x ⊓ c ∈ insert x (insert (x ⊓ ts) C) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with h | h
      · rw [h, inf_idem]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h with h | h
      · rw [h, ← inf_assoc, inf_idem]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases L c h with h' | h'
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')
      · rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hmc : ∀ c ∈ insert x (insert (x ⊓ ts) C),
        (x ⊓ ts) ⊓ c ∈ insert x (insert (x ⊓ ts) C) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with h | h
      · rw [h, inf_right_comm, inf_idem]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp h with h | h
      · rw [h, inf_idem]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rw [inf_assoc]
      rcases L (ts ⊓ c) (hC ts hts c h) with h' | h'
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')
      · rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with h | h
    · rw [h]; exact hxc b hb
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; exact hmc b hb
    rcases Finset.mem_insert.mp hb with h2 | h2
    · rw [h2, inf_comm a x]; exact hxc a ha
    rcases Finset.mem_insert.mp h2 with h2 | h2
    · rw [h2, inf_comm a (x ⊓ ts)]; exact hmc a ha
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hC a h b h2))
  · calc (insert x (insert (x ⊓ ts) C)).card ≤ (insert (x ⊓ ts) C).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ C.card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = C.card + 2 := by ring

lemma closure_exists {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hch : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) (hS : S.Nonempty) :
    ∃ C : Finset α, S ⊆ C ∧ Closed C ∧ C.card ≤ 2 * S.card - 1 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨{a}, le_rfl, ?_, by simp⟩
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    rw [hx, hy, inf_idem]; exact Finset.mem_singleton_self _
  | cons a s ha hs ih =>
    obtain ⟨C, hsC, hC, hcard⟩ := ih
    obtain ⟨C', hC'1, hC'2, hC'3⟩ := key hch C hC (hs.mono hsC) a
    refine ⟨C', ?_, hC'2, ?_⟩
    · intro y hy
      rw [Finset.mem_cons] at hy
      rcases hy with h | h
      · exact hC'1 (h ▸ Finset.mem_insert_self _ _)
      · exact hC'1 (Finset.mem_insert_of_mem (hsC h))
    · rw [Finset.card_cons]
      have := hs.card_pos
      omega

end OMA.X_mo_131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ hch S hS m
  obtain ⟨C, hSC, hC, hcard⟩ := OMA.X_mo_131787.closure_exists hch S hS
  have hsub : ∀ k, OMA.S_mo_131787.lcaStep^[k] S ⊆ C := by
    intro k
    induction k with
    | zero => simpa using hSC
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      unfold OMA.S_mo_131787.lcaStep
      refine Finset.union_subset ih ?_
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_product] at hp
      exact hC _ (ih hp.1) _ (ih hp.2)
  exact (Finset.card_le_card (hsub m)).trans hcard
