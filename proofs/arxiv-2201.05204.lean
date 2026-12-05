import OMAStatements.S_arxiv_2201_05204

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2201_05204

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05204.main := by
  intro l hl a b
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab)
    simpa only [ne_comm,abs_sub_comm b a,add_comm (phi l b)] using h
  have he : {t : ℝ | sgn (a+t) ≠ sgn (b+t)} = Ico (-b) (-a) := by
    ext t
    simp only [mem_setOf_eq,sgn,mem_Ico]
    split_ifs <;> norm_num <;> grind
  have hm : volume (Icc (-l) l ∩ Ico (-b) (-a)) = volume (Icc (-l) l ∩ Icc (-b) (-a)) :=
    measure_congr (Filter.EventuallyEq.inter Filter.EventuallyEq.rfl Ico_ae_eq_Icc)
  rw [he,cond_apply measurableSet_Icc,hm,Icc_inter_Icc,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by linarith : 0 ≤ l - -l),
    ENNReal.toReal_ofReal',abs_of_nonpos (sub_nonpos.mpr hab)]
  rw [show l - -l = 2*l by ring,mul_inv_cancel_left₀ (by positivity : 2*l ≠ 0)]
  change |max (min l (-a) - max (-l) (-b)) 0 - -(a-b)| ≤ phi l a + phi l b
  simp only [phi,abs_le,abs,max_def,min_def]
  split_ifs <;> linarith

