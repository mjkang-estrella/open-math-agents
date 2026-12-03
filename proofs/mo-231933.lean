import OMAStatements.S_mo_231933

open Filter Topology OMA.S_mo_231933 in
theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], ?_, ?_⟩
  · intro m hm
    have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < (m:ℝ)*((m:ℝ)+1) := by positivity
    simp only [charge, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hpos).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (m:ℝ) + 3 by positivity)]
    · apply sub_lt_sub_left
      apply div_lt_div_of_pos_left (by norm_num) hpos
      nlinarith
    · linarith [div_pos (show (0:ℝ)<6 by norm_num) hpos]
  · have h : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun m : ℕ => (m:ℝ)*((m:ℝ)+1)) atTop atTop :=
      h.atTop_mul_atTop₀ (h.atTop_add tendsto_const_nhds)
    unfold charge
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (h'.const_div_atTop 6)
