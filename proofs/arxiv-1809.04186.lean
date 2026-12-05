import OMAStatements.S_arxiv_1809_04186

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_04186.main := by
  intro n m k hnk
  simp only
  have hinv : (OMA.S_arxiv_1809_04186.seifertMatrix n m k + (OMA.S_arxiv_1809_04186.seifertMatrix n m k).transpose)⁻¹ =
      -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_arxiv_1809_04186.seifertMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (-4 : ℚ) * hnk | linear_combination (0 : ℚ) * hnk
  refine ⟨hinv, fun x y => ?_⟩
  rw [hinv]
  have hlin : -(![x, y] ⬝ᵥ ((-!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n]) *ᵥ ![x, y])) =
      2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  refine ⟨hlin, fun hn hk => ?_⟩
  rw [hlin]
  have hfac : k * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) = (k * x - m * y) * (k * x - (m - 1) * y) := by
    linear_combination y ^ 2 * hnk
  constructor
  · intro h0
    have : (k * x - m * y) * (k * x - (m - 1) * y) = 0 := by
      rw [← hfac]
      have : k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2 = 0 := by linear_combination h0 / 2
      rw [this, mul_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  · intro h
    have h2 : (k * x - m * y) * (k * x - (m - 1) * y) = 0 := by
      rcases h with h | h
      · rw [show k * x - m * y = 0 by linear_combination h, zero_mul]
      · rw [show k * x - (m - 1) * y = 0 by linear_combination h, mul_zero]
    rw [← hfac] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left hk
    linear_combination 2 * h3
