import OMAStatements.S_mo_318806

open Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  let tag (t : ℝ) : Bool := decide (1 ≤ t)
  let P (s t : ℝ) (i j : Bool) : ℝ :=
    if (i ^^ tag s) = (j ^^ tag t) then 1 else 0
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    simp only [P]
    split <;> positivity
  · intro s t _ i
    cases i <;> cases hs : tag s <;> cases ht : tag t <;> simp [P, hs, ht]
  · intro t i j
    cases i <;> cases j <;> cases ht : tag t <;> simp [P, ht]
  · intro s u t _ _ i j
    cases i <;> cases j <;> cases hs : tag s <;> cases hu : tag u <;> cases ht : tag t <;>
      simp [P, hs, hu, ht]
  · intro hc
    have h01 : P 0 1 false true = 1 := by norm_num [P, tag]
    have hzero : Tendsto (fun t : ℝ => P 0 t false true) (𝓝[<] 1) (𝓝 0) := by
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ))] with t ht
      have h : ¬ 1 ≤ t := not_le_of_gt ht
      norm_num [P, tag, h]
    have he := tendsto_nhds_unique hc.continuousWithinAt hzero
    change P 0 1 false true = 0 at he
    rw [h01] at he
    norm_num at he
