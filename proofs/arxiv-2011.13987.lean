import OMAStatements.S_arxiv_2011_13987

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd₂ J hJ
  let μ : Fin d₂ → ℝ := fun i => if i.val = 0 then 1 else 0
  have hμ : μ ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hd₂⟩
    simp [μ] at this
  have hsum : (∑ i, μ i ^ 2) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hd₂⟩]
    · simp [μ]
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [μ, this]
    · simp
  have h := hJ μ hμ
  rw [hsum, neg_smul, one_smul] at h
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hdet
  nlinarith [sq_nonneg (J μ).det]
