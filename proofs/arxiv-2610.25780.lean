import OMAStatements.S_arxiv_2610_25780

open OMA.S_arxiv_2610_25780 Set
open scoped InnerProductSpace

namespace OMA.X_arxiv_2610_25780

lemma sum_antisymm {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Fin N → Fin N → E) (h : ∀ i j, W j i = -W i j) :
    (∑ i, ∑ j, W i j) = 0 := by
  let total := ∑ i, ∑ j, W i j
  have hn : total = -total := by
    dsimp [total]
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib, ← h]
  have hh : (2 : ℝ) • total = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hn
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

lemma steady {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ}
    (d : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, f t = f 0 := by
  apply constant_of_has_deriv_right_zero (fun t ht => (d t ht).continuousWithinAt)
  intro t ht
  exact (d t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end OMA.X_arxiv_2610_25780

open OMA.X_arxiv_2610_25780 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _ T _ A _ _ even symm radial s _ _ z ode t ht
  have cancel (u : ℝ) :
      (∑ i, force A (s u) (z u) i) = 0 ∧
      (∑ i, 2 * ⟪z u i, force A (s u) (z u) i⟫_ℝ) = 0 := by
    let W (i j : Fin N) := A (z u i - z u j) (s u (z u i) - s u (z u j))
    have swap (i j) : W j i = - W i j := by
      dsimp [W]
      rw [← neg_sub (z u i), even, ← neg_sub (s u (z u i)), map_neg]
    have work (i j) : ⟪z u j, W j i⟫_ℝ = -⟪z u i, W i j⟫_ℝ := by
      have h : ⟪z u i - z u j, W i j⟫_ℝ = 0 := by
        dsimp [W]
        rw [symm, radial, inner_zero_left]
      rw [inner_sub_left, sub_eq_zero] at h
      rw [swap, inner_neg_right, h]
    constructor
    · change (∑ i, (-(N:ℝ)⁻¹) • (∑ j, W i j)) = 0
      rw [← Finset.smul_sum, sum_antisymm W swap, smul_zero]
    · simp only [force, real_inner_smul_right, inner_sum]
      change (∑ i, 2 * (-(N:ℝ)⁻¹ * ∑ j, ⟪z u i, W i j⟫_ℝ)) = 0
      simp_rw [← mul_assoc, ← Finset.mul_sum]
      rw [sum_antisymm _ work, mul_zero]
  constructor
  · congr 1
    exact steady (f := fun u => ∑ i, z u i) (fun u hu => by
      rw [← (cancel u).1]
      exact HasDerivWithinAt.fun_sum (fun i _ => ode u hu i)) t ht
  · congr 1
    exact steady (f := fun u => ∑ i, ‖z u i‖^2) (fun u hu => by
      nth_rw 1 [← (cancel u).2]
      exact HasDerivWithinAt.fun_sum (fun i _ => (ode u hu i).norm_sq)) t ht
