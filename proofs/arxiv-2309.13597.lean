import OMAStatements.S_arxiv_2309_13597

open OMA.S_arxiv_2309_13597 MeasureTheory Real Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13597.main := by
  intro α hα hα'
  constructor
  · intro T hT p hp hp'
    have hpp : 0 < p := by linarith
    have hq : -1 < (α-1)*p := by
      have e := (lt_inv_comm₀ hpp (by linarith : 0 < 1-α)).mp hp'
      have e' := (lt_div_iff₀ hpp).mp (show 1-α < 1/p by simpa [one_div] using e)
      nlinarith
    have raw : MemLp (fun t : ℝ => t^(α-1)) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) := by
      apply (integrable_norm_rpow_iff (by fun_prop) (by simp [hpp]) (by simp)).mp
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := T) hq)
      apply (hi.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
      intro t ht
      simp [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.1.le _),ENNReal.toReal_ofReal hpp.le,
        Real.rpow_mul ht.1.le]
    unfold k2
    simpa [div_eq_mul_inv] using raw.mul_const (Real.Gamma α)⁻¹
  · intro a ha
    have eq : (∫ t in (0:ℝ)..a, |k2 α t|^2) =
        ∫ t in (0:ℝ)..a, t^((α-1)*2) / (Real.Gamma α)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha]
      intro t ht
      simp only [k2,sq_abs,div_pow]
      rw [Real.rpow_mul ht.1, Real.rpow_two]
    rw [eq,intervalIntegral.integral_div,integral_rpow (Or.inl (by linarith)),
      show (α-1)*2+1=2*α-1 by ring,Real.zero_rpow (by linarith),sub_zero,div_div, mul_comm (2*α-1)]
