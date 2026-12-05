import OMAStatements.S_arxiv_2110_07001

open OMA.S_arxiv_2110_07001 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07001.main := by
  have step (n : ℕ) :
      numerator (n+1) = C ((n : ℂ)+1) * (X * numerator n) +
        (X * (numerator n).derivative - X^2 * (numerator n).derivative) := by
    simp only [numerator, map_add, C_eq_natCast, map_one]
    ring
  have bounds (n : ℕ) : (numerator n).natDegree ≤ n + 1 ∧ (numerator n).coeff 0 = 0 := by
    induction n with
    | zero => simp [numerator]
    | succ n ih =>
      let P := numerator n
      have hP : P.natDegree ≤ n+1 := ih.1
      have hd := P.natDegree_derivative_le
      have hd' : P.derivative.natDegree ≤ n := by omega
      rw [step]
      refine ⟨?_, ?_⟩
      · apply natDegree_add_le_of_degree_le
        · exact (natDegree_C_mul_le _ _).trans
            (by simpa only [Nat.add_comm 1] using natDegree_mul_le_of_le natDegree_X_le hP)
        · apply le_trans (natDegree_sub_le _ _)
          apply max_le
          · exact (natDegree_mul_le_of_le natDegree_X_le hd').trans (by omega)
          · simpa only [Nat.add_comm 2] using
              natDegree_mul_le_of_le (natDegree_X_pow_le (R := ℂ) 2) hd'
      · simp [coeff_X_pow_mul']
  intro n
  refine ⟨(bounds n).1, (bounds n).2, ?_⟩
  intro i hi hin
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+1 := ⟨i-1, by omega⟩
  cases k with
  | zero =>
    rw [step, coeff_add, coeff_C_mul, coeff_X_mul, coeff_sub, coeff_X_mul, coeff_derivative,
      coeff_X_pow_mul']
    norm_num [(bounds n).2]
  | succ k =>
    have hk : k ≤ n := by omega
    have hsub : n + 2 - (k + 1 + 1) = n - k := by omega
    rw [step, coeff_add, coeff_C_mul, coeff_X_mul, coeff_sub, coeff_X_mul,
      show k + 1 + 1 = k + 2 from rfl, coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    rw [show n + 2 - (k + 2) = n - k by omega, Nat.cast_sub hk]
    rw [show k + 2 - 1 = k + 1 by omega]
    push_cast
    ring
