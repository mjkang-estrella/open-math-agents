import OMAStatements.S_mo_331509

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro Ω _ μ _ Y _ f g hg
  let q := Y.mkQL
  letI : IsClosed (Y : Set (Lp ℝ 1 μ)) := Y.closed_of_finiteDimensional
  have hdist (x : Lp ℝ 1 μ) : ‖q x‖ = Metric.infDist x Y :=
    QuotientAddGroup.norm_mk (S := Y.toAddSubgroup) x
  have hq (x : Lp ℝ 1 μ) : ‖q x‖ ≤ ‖x‖ := by
    rw [hdist]
    simpa [dist_zero_right] using
      (Metric.infDist_le_dist_of_mem (x := x) (Y.zero_mem : (0 : Lp ℝ 1 μ) ∈ (Y : Set _)))
  constructor
  · intro h
    have hnorm : ‖q (f - g)‖ = ‖f - g‖ := by
      apply le_antisymm (hq _)
      rw [hdist]
      apply (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr
      intro y hy
      rw [dist_eq_norm]
      simpa only [sub_add_eq_sub_sub] using h (g+y) (Y.add_mem hg hy)
    by_cases hn : ‖q (f-g)‖ = 0
    · refine ⟨0, by simp, by simp, ?_⟩
      simpa only [ContinuousLinearMap.zero_apply] using hn.symm.trans hnorm
    · obtain ⟨l, hl, happly⟩ := exists_dual_vector ℝ (q (f-g)) hn
      refine ⟨l.comp q, ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_, ?_, ?_⟩
      · intro x
        simpa only [ContinuousLinearMap.comp_apply, one_mul, hl] using
          (l.le_opNorm (q x)).trans (by rw [hl, one_mul]; exact hq x)
      · intro y hy
        have hey : q y = 0 := (Submodule.Quotient.mk_eq_zero (p := Y)).mpr hy
        simp [hey]
      · change l (q (f-g)) = ‖f-g‖
        exact happly.trans hnorm
  · rintro ⟨l, hl, hY, happly⟩ h hh
    have he : l (f-g) = l (f-h) := by simp [map_sub, hY g hg, hY h hh]
    calc
      ‖f - g‖ = ‖l (f-h)‖ := by rw [← he, happly]; simp
      _ ≤ ‖l‖ * ‖f-h‖ := l.le_opNorm _
      _ ≤ ‖f-h‖ := mul_le_of_le_one_left (norm_nonneg _) hl
