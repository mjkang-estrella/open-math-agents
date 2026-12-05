import OMAStatements.S_mo_395864

open OMA.S_mo_395864 in
theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  constructor
  · refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩⟩
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single, norm_one]
  · intro v hv
    have hn := Metric.mem_sphere.mp hv
    rw [dist_zero_right] at hn
    have hset : {s : ℝ | 0 < s ∧ dist (s • v) (0 : Plane) = s} = Set.Ioi 0 := by
      ext s
      refine ⟨fun h => h.1, fun hs => ⟨hs, ?_⟩⟩
      rw [dist_zero_right, norm_smul, hn, mul_one, Real.norm_of_nonneg hs.le]
    rw [hset]
    exact (not_bddAbove_Ioi (a := (0 : ℝ)))
