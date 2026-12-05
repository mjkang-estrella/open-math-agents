import OMAStatements.S_arxiv_2111_04705
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2111_04705

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04705.main := by
  intro n₁ n₂ d Ω _ μ _ score assignment hn₁ hn₂ hdet ω
  set c : ℝ := (n₂ : ℝ) / ((n₁ : ℝ) + n₂) with hc
  have h1 : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  have h2 : (0 : ℝ) < n₂ := by exact_mod_cast hn₂
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hp : ∀ ω' k, pooledContrast score assignment ω' k =
      c * groupDifference score assignment ω' k := by
    intro ω' k
    unfold pooledContrast groupDifference
    have hs : (∑ i, score i k) = (∑ i : Fin n₁, score (assignment ω' (Sum.inl i)) k) +
        ∑ i : Fin n₂, score (assignment ω' (Sum.inr i)) k := by
      rw [← Fintype.sum_sum_type (f := fun i => score (assignment ω' i) k)]
      exact (Equiv.sum_comp (assignment ω') (fun i => score i k)).symm
    rw [hs, hc]
    field_simp
    ring
  have hfun : pooledContrast score assignment = fun ω' => c • groupDifference score assignment ω' := by
    funext ω' k; rw [hp]; rfl
  have hcov : scoreCovariance μ (pooledContrast score assignment) =
      (c * c) • scoreCovariance μ (groupDifference score assignment) := by
    ext i j
    simp only [scoreCovariance, Matrix.smul_apply, smul_eq_mul, hp]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  unfold statistic
  set A := scoreCovariance μ (groupDifference score assignment) with hA
  have hinv : ((c * c) • A)⁻¹ = (c * c)⁻¹ • A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero hc0 hc0), one_smul]
  rw [hcov, hinv, hfun]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    invOf_eq_inv]
  field_simp
