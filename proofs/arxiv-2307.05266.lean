import OMAStatements.S_arxiv_2307_05266

open Matrix OMA.S_arxiv_2307_05266
open scoped Matrix

namespace OMA.X_arxiv_2307_05266

private theorem nonneg {V : Type} [Fintype V] (v : V → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end OMA.X_arxiv_2307_05266

open OMA.X_arxiv_2307_05266 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_05266.main := by
  intro P V Q _ _ _ _ B C wall hBC p u lam hp hlam hvel hdiv
  let D := diagonal wall
  change (Bᵀ * B + Cᵀ * C + Dᵀ * D) *ᵥ u = Bᵀ *ᵥ p at hvel
  simp only [add_mulVec, ← mulVec_mulVec, hdiv, mulVec_smul] at hvel
  have henergy := congrArg (fun x => u ⬝ᵥ x) hvel
  simp only [dotProduct_add, dotProduct_smul, dotProduct_transpose_mulVec, hdiv,
    smul_eq_mul] at henergy
  constructor
  · intro heq
    rw [heq, one_mul, one_mul] at henergy
    have hh : D *ᵥ u ⬝ᵥ D *ᵥ u = 0 := by linarith [nonneg (C *ᵥ u), nonneg (D *ᵥ u)]
    exact dotProduct_self_eq_zero.mp hh
  · intro hw
    change D *ᵥ u = 0 at hw
    rw [hw, mulVec_zero, add_zero] at hvel
    have hB := congrArg (B *ᵥ ·) hvel
    simp only [mulVec_add, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc B (Cᵀ) C, hBC, Matrix.zero_mul, zero_mulVec, add_zero] at hB
    have hBt : Bᵀ *ᵥ p ≠ 0 := by
      intro hz
      have he := dotProduct_transpose_mulVec B u p
      rw [hz, dotProduct_zero, hdiv, dotProduct_smul, smul_eq_mul] at he
      exact hp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hlam))
    have hBB : (B * Bᵀ) *ᵥ p ≠ 0 := by
      intro hz
      have he := congrArg (dotProduct p) hz
      simp only [← mulVec_mulVec, dotProduct_zero] at he
      rw [← transpose_transpose B, dotProduct_transpose_mulVec, transpose_transpose] at he
      exact hBt (dotProduct_self_eq_zero.mp he)
    have he : (lam - 1) • ((B * Bᵀ) *ᵥ p) = 0 := by rw [sub_smul, one_smul, hB, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hBB)
