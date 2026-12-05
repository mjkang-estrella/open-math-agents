import OMAStatements.S_arxiv_2312_06023

open OMA.S_arxiv_2312_06023 MeasureTheory
open scoped Matrix ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023.main := by
  intro X n m B _ hB hlow x k i j hk
  rcases hk with h | h
  · exact hlow x k i j h
  · have hpair : coefficient B x k i j = -star (coefficient B x (-k) j i) := by
      change fourierCoeff (fun θ => B x θ i j) k =
        -conj (fourierCoeff (fun θ => B x θ j i) (-k))
      rw [fourierCoeff, fourierCoeff, ← integral_conj, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with θ
      have hh : conj (B x θ j i) = -B x θ i j := by
        have h' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (hB x θ)
        exact h'
      rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, ← fourier_neg, hh, mul_neg, neg_neg]
    rw [hpair, hlow x (-k) j i (by omega), star_zero, neg_zero]
