import OMAStatements.S_mo_185665

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_185665.main := by
  intro k
  constructor
  · intro r hr
    have hder : deriv (fun x : ℝ => x ^ 2 + k) = fun x => 2 * x := by
      funext x
      simpa using ((hasDerivAt_pow 2 x).add_const k).deriv
    have hder₂ : deriv (fun x : ℝ => 2 * x) r = 2 := by
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).deriv
    rw [hder, hder₂]
    field_simp [hr] <;> ring
  · have hq : Tendsto (fun r : ℝ => k / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have ht : Tendsto (fun r : ℝ => 1 + k / r ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add hq
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp [hr.ne'] <;> ring
