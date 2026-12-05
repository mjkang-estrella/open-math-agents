import OMAStatements.S_arxiv_1903_01420

open OMA.S_arxiv_1903_01420 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420.main := by
  intro n d Q p hp
  have hcast (j : Fin n) : j.castSucc < j.succ := by
    change j.val < j.val + 1
    omega
  have hmul (j : Fin n) (s : ℝ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
      (a b : Fin (n+1)) :
      (x n j s * M) a b = M a b + if a = j.castSucc then s * M j.succ b else 0 := by
    rw [x, add_mul, one_mul, Matrix.add_apply]
    split_ifs with h
    · subst a
      rw [Matrix.single_mul_apply_same]
    · rw [Matrix.single_mul_apply_of_ne s _ _ _ _ h M]
  have hInd (d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ) :
      (∀ a b, b < a → f n d Q t a b = 0) ∧
      (∀ a, f n d Q t a a = 1) ∧
      (∀ j : Fin n, f n d Q t j.castSucc j.succ =
        ∑ k, if Q k = j then t k else 0) := by
    induction d with
    | zero =>
      refine ⟨fun a b h => ?_, by simp [f], fun j => ?_⟩
      · simp [f, Matrix.one_apply_ne (ne_of_gt h)]
      · simp [f, Matrix.one_apply_ne (hcast j).ne]
    | succ d ih =>
      let Q' : Fin d → Fin n := fun k => Q k.succ
      let t' : Fin d → ℝ := fun k => t k.succ
      have he : f n (d+1) Q t = x n (Q 0) (t 0) * f n d Q' t' := by
        simp only [f, List.ofFn_succ, List.prod_cons]
        rfl
      obtain ⟨hb, hd, hu⟩ := ih Q' t'
      rw [he]
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab
        rw [hmul, hb _ _ hab]
        split_ifs with h
        · subst a
          rw [hb _ _ (hab.trans (hcast _)), mul_zero, add_zero]
        · simp
      · intro a
        rw [hmul, hd]
        split_ifs with h
        · subst a
          rw [hb _ _ (hcast _), mul_zero, add_zero]
        · simp
      · intro j
        rw [hmul, hu j, Fin.sum_univ_succ]
        by_cases h : Q 0 = j
        · simp only [h, if_pos rfl, hd, mul_one, add_comm, Q', t']
        · have hn : j.castSucc ≠ (Q 0).castSucc := by
            intro he
            exact h (Fin.ext (congrArg Fin.val he).symm)
          simp [h, hn, Q', t']
  have hsum (t : Fin d → ℝ) : (∑ j : Fin n, f n d Q t j.castSucc j.succ) = ∑ k, t k := by
    simp_rw [(hInd d Q t).2.2]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    simp
  let A := {t : Fin d → ℝ | (∀ k, 0 ≤ t k) ∧ f n d Q t = p}
  by_cases hA : A.Nonempty
  · obtain ⟨t, ht₀, ht⟩ := hA
    have ht' : ∃ k, 0 < t k := by
      by_contra! h
      have hzero : ∀ k, t k = 0 := fun k => le_antisymm (h k) (ht₀ k)
      apply hp
      rw [← ht]
      simp [f, x, hzero]
    have hpos : 0 < ∑ k, t k :=
      sum_pos' (fun k _ => ht₀ k) (by obtain ⟨k,hk⟩ := ht'; exact ⟨k,mem_univ _,hk⟩)
    refine ⟨∑ k, t k, hpos, Set.ext fun s => ?_⟩
    constructor
    · rintro ⟨hs₀,hs⟩
      exact ⟨⟨hs₀, (hsum s).symm.trans (by rw [hs, ← ht, hsum])⟩, hs⟩
    · rintro ⟨⟨hs₀,_⟩,hs⟩
      exact ⟨hs₀,hs⟩
  · refine ⟨1,zero_lt_one,Set.ext fun t => ?_⟩
    exact ⟨fun ht => (hA ⟨t,ht⟩).elim, fun ht => ⟨ht.1.1,ht.2⟩⟩
