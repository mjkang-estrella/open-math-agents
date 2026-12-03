import OMAStatements.S_mo_316075

open MeasureTheory Filter Topology OMA.S_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hlim' : Tendsto (fun n => C * mean μ f (B n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun n => div_nonneg (integral_nonneg hf) (hr n).le) (fun n => ?_)
  have hi := setIntegral_mono_set (hfi n) (Eventually.of_forall hf) (hsub n).eventuallyLE
  unfold mean
  apply (div_le_iff₀ (hr n)).mpr
  calc
    (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ := hi
    _ = ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) * (μ (B n)).toReal :=
      (div_mul_cancel₀ _ (hb n).ne').symm
    _ ≤ ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) * (C * (μ (R n)).toReal) :=
      mul_le_mul_of_nonneg_left (hvol n) (div_nonneg (integral_nonneg hf) (hb n).le)
    _ = _ := by ring
