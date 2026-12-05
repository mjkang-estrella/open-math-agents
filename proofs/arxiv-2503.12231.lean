import OMAStatements.S_arxiv_2503_12231

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231.main := by
  intro φ c α β h
  let ψ := SchwartzMap.derivCLM ℝ ℂ φ
  have hψ : (ψ : ℝ → ℂ) = deriv φ := funext (SchwartzMap.derivCLM_apply ℝ φ)
  let F := fun t : ℝ => ((c : ℂ)^2 - α) * ψ t - β/3 * (ψ t)^3
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have hd := (ψ.differentiable t).hasDerivAt
    have hval := (hd.const_mul ((c : ℂ)^2 - α)).sub ((hd.pow 3).const_mul (β / 3))
    have hz : ((c : ℂ)^2 - α) * deriv ψ t - β/3 * (3 * ψ t ^ (3 - 1) * deriv ψ t) = 0 := by
      have ht := h t
      rw [← hψ] at ht
      norm_num
      linear_combination ht
    change HasDerivAt F (((c : ℂ)^2 - α) * deriv ψ t -
      β / 3 * ((3 : ℕ) * ψ t ^ (3 - 1) * deriv ψ t)) t at hval
    norm_num at hval hz
    rwa [hz] at hval
  have hc (t : ℝ) : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) t 0
  have ht := ψ.tendsto_cocompact
  have hlim : Tendsto F (cocompact ℝ) (𝓝 0) := by
    simpa [F] using ((tendsto_const_nhds (x := (c : ℂ)^2 - α)).mul ht).sub
      ((tendsto_const_nhds (x := β/3)).mul (ht.pow 3))
  have hz : F 0 = 0 := by
    have hu : Tendsto F (cocompact ℝ) (𝓝 (F 0)) := by
      rw [show F = (fun _ => F 0) from funext hc]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hu hlim
  intro t
  rw [← hψ]
  exact (hc t).trans hz
