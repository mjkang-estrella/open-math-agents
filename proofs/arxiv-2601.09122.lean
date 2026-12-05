import OMAStatements.S_arxiv_2601_09122

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have h1 : ∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)| = (∑ i, |v i|) ^ k := by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    simp [Finset.abs_prod]
  have h2 : (∑ i, |v i|) ≤ Real.sqrt p * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at cs
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt cs)
  have hs : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hp : Real.sqrt p ^ k = (p : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [h1, ← hp, ← mul_pow]
  exact pow_le_pow_left₀ hs h2 k
