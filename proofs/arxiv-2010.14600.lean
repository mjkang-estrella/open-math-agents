import OMAStatements.S_arxiv_2010_14600

open InnerProductSpace ContinuousLinearMap OMA.S_arxiv_2010_14600
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14600.main := by
  intro E _ _ _ K u β hβ
  let A := hessian K β
  let b := K.adjoint u
  have hip (z w : E) : ⟪A z-b,w⟫_ℝ = ⟪K z-u,K w⟫_ℝ + β*⟪z,w⟫_ℝ := by
    simp only [A,b,hessian,add_apply,comp_apply,smul_apply,id_apply,inner_sub_left,
      inner_add_left,real_inner_smul_left,adjoint_inner_left]
    ring
  have hquad (z w : E) : cost K u β (z+w) = cost K u β z +
      ⟪A z-b,w⟫_ℝ + (‖K w‖^2+β*‖w‖^2)/2 := by
    unfold cost
    rw [map_add,show K z + K w-u = K z-u+K w by abel,norm_add_sq_real,norm_add_sq_real,hip]
    ring
  have hopt (z : E) : (∀ w, cost K u β z ≤ cost K u β w) ↔ A z = b := by
    constructor
    · intro hz
      let p := A z-b
      let c := (‖K p‖^2+β*‖p‖^2)/2
      have hline (t : ℝ) : cost K u β (z+t • p) = cost K u β z + t*‖p‖^2 + t^2*c := by
        rw [hquad,map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,norm_smul]
        simp only [Real.norm_eq_abs,mul_pow,sq_abs,c,p]
        ring
      by_contra hn
      have hp : p ≠ 0 := fun he => hn (sub_eq_zero.mp he)
      have hq : 0 < ‖p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
      have hc : 0 < c := div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hβ hq)) (by norm_num)
      let t := -‖p‖^2/(2*c)
      have ht : t < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hq) (by positivity)
      have ht1 : t*c = -‖p‖^2/2 := by
        dsimp [t]
        field_simp [hc.ne']
      have htt : t*‖p‖^2+t^2*c = t*(‖p‖^2/2) := by linear_combination t * ht1
      have hneg := mul_neg_of_neg_of_pos ht (div_pos hq (by norm_num : (0:ℝ) < 2))
      have hw := hz (z+t • p)
      rw [hline] at hw
      linarith
    · intro h w
      have he := hquad z (w-z)
      rw [show z+(w-z) = w by abel,h,sub_self,inner_zero_left,add_zero] at he
      rw [he]
      exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_,hopt⟩
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB (z w : E) : B z w = ⟪A z,w⟫_ℝ := rfl
  have hc : IsCoercive B := by
    refine ⟨β,hβ,fun z => ?_⟩
    rw [hB]
    simp only [A,hessian,add_apply,comp_apply,smul_apply,id_apply,inner_add_left,
      real_inner_smul_left,adjoint_inner_left,real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖K z‖]
  let e := hc.continuousLinearEquivOfBilin
  have hE (z : E) : e z = A z := ext_inner_right ℝ (fun w => by
    exact (hc.continuousLinearEquivOfBilin_apply z w).trans (hB z w))
  refine ⟨e.symm b,(hopt _).mpr (by rw [← hE,e.apply_symm_apply]),?_⟩
  intro z hz
  apply e.injective
  rw [hE,e.apply_symm_apply]
  exact (hopt z).mp hz
