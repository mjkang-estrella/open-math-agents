import OMAStatements.S_mo_141970

open Finset Matrix OMA.S_mo_141970

theorem OMA.solution : type_of% @OMA.S_mo_141970.main := by
  classical
  intro n A hs hz hc
  have hr (i : Fin n) : ∑ j, A i j = 1 := by
    have he := congrFun hc i
    simpa [Matrix.vecMul, dotProduct, hs.apply i] using he
  have hpos (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ (A *ᵥ x) i) (i : Fin n) : 0 ≤ x i := by
    obtain ⟨j, _, hj⟩ := univ.exists_min_image x ⟨i, mem_univ i⟩
    have he : (A *ᵥ x) j ≤ x j := by
      calc
        (A *ᵥ x) j = ∑ k, A j k * x k := rfl
        _ ≤ ∑ k, A j k * x j := by
          refine sum_le_sum fun k _ => ?_
          by_cases heq : j = k
          · subst k
            exact le_rfl
          · exact mul_le_mul_of_nonpos_left (hj k (mem_univ k)) (hz j k heq)
        _ = x j := by rw [← sum_mul, hr, one_mul]
    exact (hx j).trans (he.trans (hj i (mem_univ i)))
  have hker (x : Fin n → ℝ) (hx : A *ᵥ x = 0) : x = 0 := by
    have h₁ := hpos x (by simp [hx])
    have h₂ := hpos (-x) (by simp [mulVec_neg, hx])
    funext i
    exact (h₁ i).antisymm' (neg_nonneg.mp (h₂ i))
  have hunit : IsUnit A := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have h : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
    exact sub_eq_zero.mp (hker _ h)
  refine ⟨hz, hunit, fun i j => ?_⟩
  let x : Fin n → ℝ := A⁻¹ *ᵥ Pi.single j 1
  have hx : A *ᵥ x = Pi.single j 1 := by
    dsimp [x]
    rw [mulVec_mulVec, A.mul_nonsing_inv ((A.isUnit_iff_isUnit_det).mp hunit), one_mulVec]
  have hnon (k : Fin n) : 0 ≤ (A *ᵥ x) k := by
    rw [hx]
    by_cases hk : k = j <;> simp [hk, Pi.single, Function.update]
  simpa [x, Matrix.mulVec_single_one] using hpos x hnon i
