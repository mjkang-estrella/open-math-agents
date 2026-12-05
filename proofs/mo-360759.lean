import OMAStatements.S_mo_360759

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_360759.main := by
  intro V _ _ G _
  let M := G.lapMatrix ℝ
  have hM : M.IsHermitian := G.isHermitian_lapMatrix (R := ℝ)
  let b := hM.eigenvectorBasis
  let freq := hM.eigenvalues
  refine ⟨b,freq,hM.mulVec_eigenvectorBasis,fun x => ⟨b.sum_repr x,?_,?_⟩⟩
  · rw [← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map]
  · have he := congrArg (fun y : EuclideanSpace ℝ V => WithLp.ofLp y) (b.sum_repr x)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at he
    change M *ᵥ WithLp.ofLp x = _
    rw [← he,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mulVec_smul,hM.mulVec_eigenvectorBasis,smul_smul,mul_comm]
