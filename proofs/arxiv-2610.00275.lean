import OMAStatements.S_arxiv_2610_00275

open Metric Set OMA.S_arxiv_2610_00275
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_00275.main := by
  constructor
  · intro d f H δ _ hH hLip hδ x
    have hne : (goldstein f δ x).Nonempty :=
      ⟨gradient f x, subset_closure (subset_convexHull ℝ _ ⟨x, mem_closedBall_self hδ.le, rfl⟩)⟩
    have hsub : goldstein f δ x ⊆ closedBall (gradient f x) (H * δ) := by
      apply closure_minimal _ isClosed_closedBall
      apply convexHull_min _ (convex_closedBall _ _)
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      exact (hLip y x).trans (mul_le_mul_of_nonneg_left hy hH)
    have hl : ‖gradient f x‖ - H * δ ≤ goldsteinResidual f δ x := by
      refine (le_infDist hne).mpr fun v hv => ?_
      have h := hsub hv
      rw [mem_closedBall, dist_comm, dist_eq_norm] at h
      rw [dist_zero_left]
      have he := norm_add_le (gradient f x - v) v
      rw [sub_add_cancel] at he
      linarith
    linarith
  · intro d L₀ ε Δ R δ x₀ hd hε hL hR hΔ hδ
    have hεΔ : ε < Δ / R := by
      apply (lt_div_iff₀ hR).mpr
      rw [mul_comm]
      exact (lt_div_iff₀ hε).mp hΔ
    obtain ⟨a, hea, ha⟩ := exists_between (lt_min hL hεΔ)
    have ha₀ : 0 < a := hε.trans hea
    have haL : a ≤ L₀ := ha.le.trans (min_le_left _ _)
    have haΔ : a * R ≤ Δ := (le_div_iff₀ hR).mp (ha.le.trans (min_le_right _ _))
    let v : EuclideanSpace ℝ (Fin d) := a • EuclideanSpace.single ⟨0, hd⟩ 1
    let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v
    have hv : ‖v‖ = a := by
      simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos ha₀, PiLp.norm_single]
    have hg (x : EuclideanSpace ℝ (Fin d)) : gradient (fun y => L y) x = v := by
      exact (show HasGradientAt (fun y => L y) v x from L.hasFDerivAt).gradient
    refine ⟨L, L.contDiff, ?_, ?_, ?_, ?_⟩
    · intro H hH x y
      rw [hg, hg, sub_self, norm_zero]
      positivity
    · intro x y
      rw [← map_sub]
      have h := abs_real_inner_le_norm v (x - y)
      change |⟪v, x - y⟫_ℝ| ≤ L₀ * ‖x - y‖
      rw [hv] at h
      exact h.trans (mul_le_mul_of_nonneg_right haL (norm_nonneg _))
    · intro x hx
      have h := abs_real_inner_le_norm v (x₀ - x)
      rw [hv] at h
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hx
      rw [← map_sub]
      change ⟪v, x₀ - x⟫_ℝ ≤ Δ
      exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hx ha₀.le).trans haΔ))
    · intro x
      have himage : gradient (fun y => L y) '' closedBall x δ = {v} := by
        ext w
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [hg]
          exact mem_singleton _
        · rintro rfl
          exact ⟨x, mem_closedBall_self hδ.le, hg x⟩
      change ε < goldsteinResidual (fun y => L y) δ x ∧ ε < ‖gradient (fun y => L y) x‖
      rw [hg, hv, goldsteinResidual, goldstein, himage, convexHull_singleton, closure_singleton,
        infDist_singleton, dist_zero_left, hv]
      exact ⟨hea, hea⟩
