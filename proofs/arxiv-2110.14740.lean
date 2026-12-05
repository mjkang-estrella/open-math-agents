import OMAStatements.S_arxiv_2110_14740

open Matrix OMA.S_arxiv_2110_14740

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  classical
  have hHV : H K ℓ * V K ℓ = Jb K (ℓ + 1) := by
    ext i j
    simp only [Matrix.mul_apply, H, V, Jb, Matrix.of_apply]
    by_cases hi : i.val < ℓ
    · let k : Fin ℓ := ⟨i.val, hi⟩
      rw [Finset.sum_eq_single k]
      · simp [k]
      · intro b _ hbk
        have hn : i.val ≠ b.val := fun h => hbk (Fin.ext h.symm)
        simp [hn]
      · simp
    · have hj : j.val ≠ i.val + 1 := by omega
      rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro b _
      have hb : i.val ≠ b.val := by omega
      simp [hb]
  have hVH : V K ℓ * H K ℓ = Jb K ℓ := by
    ext i j
    simp only [Matrix.mul_apply, H, V, Jb, Matrix.of_apply]
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro b _ hb
      have hn : b.val ≠ j.val := fun he => hb (Fin.ext he)
      simp [hn]
    · simp
  simp [hHV, hVH]
