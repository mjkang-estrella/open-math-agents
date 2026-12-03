import OMAStatements.S_mo_124903

namespace OMA.P_mo_124903
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

private lemma ui {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {C : ℝ≥0} (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ i, eLpNorm (F i) 2 μ ≤ C) : UnifIntegrable F 1 μ := by
  intro ε he
  let r := ε/((C : ℝ)+1)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r^2,by positivity,?_⟩
  intro i s hs hδ
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (μ := μ.restrict s) (hm i).restrict
  rw [Measure.restrict_apply_univ] at hh
  norm_num at hh
  have hrest := (eLpNorm_restrict_le (F i) 2 μ s).trans (hb i)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  refine hh.trans ?_
  calc
    _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (r^2)) ^ (1/2 : ℝ) := by gcongr
    _ = ENNReal.ofReal ((C : ℝ)*r) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),← Real.sqrt_eq_rpow,
        Real.sqrt_sq hr.le,ENNReal.ofReal_mul C.coe_nonneg]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have h : r*((C : ℝ)+1) = ε := by dsimp [r]; field_simp
      nlinarith)

end OMA.P_mo_124903

open OMA.P_mo_124903 MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω mΩ μ _ m hsub D Z hm ⟨C,hC⟩ hzero hlim
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (1 : ℝ)
  let F := fun n => D (a n)
  have hF n : AEStronglyMeasurable[mΩ] (F n) μ := hm _ (ha n)
  have hB n : eLpNorm (F n) 2 μ ≤ C := hC _ (ha n)
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (Z x)) :=
    hlim.mono fun x hx => hx.comp ht
  have hZ : MemLp Z 2 μ := ⟨aestronglyMeasurable_of_tendsto_ae atTop hF hL,
    (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hB) hF hL).trans_lt ENNReal.coe_lt_top⟩
  refine ⟨hZ,?_⟩
  have hZ1 : MemLp Z 1 μ := hZ.mono_exponent (by norm_num)
  have conv := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hF hZ1 (ui hF hB) hL
  have lb n : eLpNorm (μ[Z | m]) 1 μ ≤ eLpNorm (F n - Z) 1 μ := by
    have hF2 : MemLp (F n) 2 μ := ⟨hF n,(hB n).trans_lt ENNReal.coe_lt_top⟩
    have heq := condExp_sub (hF2.integrable (by norm_num)) (hZ1.integrable le_rfl) m
    have hneg : μ[F n - Z | m] =ᵐ[μ] -(μ[Z | m]) := by
      filter_upwards [heq,hzero (a n) (ha n)] with x hx hx0
      change μ[F n | m] x = 0 at hx0
      simpa [Pi.sub_apply,Pi.neg_apply,hx0] using hx
    have hc := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := m) (F n - Z) le_rfl
    rwa [eLpNorm_congr_ae hneg,eLpNorm_neg] at hc
  have hnorm := le_of_tendsto_of_tendsto tendsto_const_nhds conv (Eventually.of_forall lb)
  exact (eLpNorm_eq_zero_iff integrable_condExp.aestronglyMeasurable one_ne_zero).mp
    (le_bot_iff.mp hnorm)

