import OMAStatements.S_arxiv_2111_14689

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hσe : MonoidAlgebra.of ℚ G σ * e = e := by
    simp only [e, mul_smul_comm, Finset.mul_sum, ← map_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun g => rfl)
  have h1 : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) = 1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hσe, sub_self, sub_zero]
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, h1]
