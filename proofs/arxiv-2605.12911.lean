import OMAStatements.S_arxiv_2605_12911

open scoped TensorProduct
open UniversalEnvelopingAlgebra OMA.S_arxiv_2605_12911

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow]
  have hp (x : L) : primitiveCoproduct (ι ℂ x) =
      (ι ℂ x ⊗ₜ[ℂ] 1) + (1 ⊗ₜ[ℂ] ι ℂ x) := by
    unfold primitiveCoproduct
    rw [lift_ι_apply]
    rfl
  rw [hp]
  simp only [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  abel
