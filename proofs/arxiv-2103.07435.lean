import OMAStatements.S_arxiv_2103_07435

open Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hw f
  let u := f - ⟪e,f⟫_ℝ • e
  have hz : ⟪e,u⟫_ℝ = 0 := by simp [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  have hsq : Tendsto (fun j => ‖P j u‖^2) atTop (𝓝 0) := by
    simpa [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, hz] using hw u u
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hu : Tendsto (fun j => P j u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hnorm
  apply tendsto_sub_nhds_zero_iff.mp
  simpa [u,hP] using hu
