import OMAStatements.S_mo_257283

open OMA.S_mo_257283 Set

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  let B : Set (EuclideanSpace ℂ (Fin n)) := Metric.closedBall 0 b
  have hB : B = {x | ‖x‖ ≤ b} := by ext x; simp [B, dist_zero_right]
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ B := by rw [hB]; simpa
  have hc : Continuous (outputNorm A) := by
    unfold outputNorm
    apply continuous_finsetSum _ fun i _ => Continuous.norm ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ j)
  have hz : outputNorm A 0 = 0 := by simp [outputNorm]
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall 0 b).exists_isMaxOn ⟨0, h0⟩ hc.continuousOn
  have hord : OrdConnected (outputNorm A '' B) :=
    (((convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) b)).isPreconnected.image _ hc.continuousOn).ordConnected
  refine ⟨x₀, by simpa [B, dist_zero_right] using hx₀, ?_⟩
  rw [← hB]
  apply subset_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, hmax hx⟩
  · exact hord.out (hz ▸ mem_image_of_mem (outputNorm A) h0) (mem_image_of_mem (outputNorm A) hx₀)
