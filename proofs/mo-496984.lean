import OMAStatements.S_mo_496984

open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  classical
  rintro ⟨F,g,hg,hsq⟩
  let R : ℝ := 1 + ∑ z ∈ F, ‖z‖
  have hr : 1 ≤ R := by dsimp [R]; linarith [Finset.sum_nonneg (s := F) (fun t _ => norm_nonneg t)]
  have hrp : 0 < R := by linarith
  let S := sphere (0:ℂ) R
  have norm_eq {z : ℂ} (hz : z ∈ S) : ‖z‖ = R := by simpa [S,mem_sphere] using hz
  have nz {z : ℂ} (hz : z ∈ S) : z ≠ 0 := by
    intro h; have := norm_eq hz; simp [h] at this; linarith
  have avoid {z : ℂ} (hz : z ∈ S) : z^2 ∉ F := by
    intro hm
    have hb := Finset.single_le_sum (f := fun t : ℂ => ‖t‖) (fun t _ => norm_nonneg t) hm
    rw [norm_pow,norm_eq hz] at hb
    change R^2 ≤ ∑ z ∈ F, ‖z‖ at hb
    have he : ∑ z ∈ F, ‖z‖ = R-1 := by dsimp [R]; ring
    rw [he] at hb
    nlinarith [sq_nonneg (R-1)]
  let f (z : ℂ) := g (z^2)/z
  have hc : ContinuousOn f S :=
    (hg.continuousOn.comp (continuousOn_id.pow 2) (fun _ hz => avoid hz)).div continuousOn_id (fun _ hz => nz hz)
  have vals {z : ℂ} (hz : z ∈ S) : f z ∈ ({1,-1} : Set ℂ) := by
    have hh : (f z)^2=1 := by dsimp [f]; rw [div_pow,hsq _ (avoid hz),div_self (pow_ne_zero _ (nz hz))]
    exact (sq_eq_one_iff.mp hh)
  have sub : (f '' S).Subsingleton := by
    apply ((isPreconnected_sphere (by simp) (0:ℂ) R).image f hc).isDiscrete_iff_subsingleton.mp
    exact (((Set.finite_singleton (-1:ℂ)).insert 1).subset (by rintro _ ⟨_,hz,rfl⟩; exact vals hz)).isDiscrete
  have hR : (R:ℂ) ∈ S := by simp [S,mem_sphere,abs_of_pos hrp]
  have hnR : -(R:ℂ) ∈ S := by simpa [S,mem_sphere] using hR
  have he := sub (mem_image_of_mem f hR) (mem_image_of_mem f hnR)
  have hv := vals hR
  have hn : f (-(R:ℂ)) = -f R := by simp [f,neg_sq,div_neg]
  rw [hn] at he
  change f R = 1 ∨ f R = -1 at hv
  rcases hv with h|h <;> rw [h] at he <;> norm_num at he

