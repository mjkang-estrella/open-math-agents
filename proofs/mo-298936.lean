import OMAStatements.S_mo_298936

namespace OMA.X_mo_298936

open MeasureTheory OMA.S_mo_298936

theorem kernel_deriv (ε t : ℝ) : HasDerivAt (kernel ε)
    (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-ε * t)) (Real.exp (-ε * t) * (-ε * 1)) t :=
    ((hasDerivAt_id t).const_mul (-ε)).exp
  have h2 := (hasDerivAt_id t).mul h1
  have h3 := h2.prodMk h1
  convert h3 using 1
  all_goals first
    | (funext x; simp [kernel])
    | (ext <;> simp [kernel] <;> ring)

theorem comp_bound (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : ℝ)
    (hs : s ∈ Set.Ioc 0 t) :
    |(kernel ε (t - s)).1| ≤ 1 ∧ |(kernel ε (t - s)).2| ≤ 1 := by
  obtain ⟨hs0, hst⟩ := hs
  have hu0 : 0 ≤ t - s := by linarith
  have hu1 : t - s ≤ 1 := by linarith [ht.2]
  have he : Real.exp (-ε * (t - s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have he0 : 0 < Real.exp (-ε * (t - s)) := Real.exp_pos _
  simp only [kernel]
  rw [abs_of_nonneg (mul_nonneg hu0 he0.le), abs_of_pos he0]
  constructor
  · nlinarith
  · exact he

theorem input_abs : (fun s => |input s|) = input := by
  funext s
  unfold input
  by_cases h : s ∈ Set.Ioc (0 : ℝ) 1 <;> simp [h]

theorem input_int : Integrable input :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

theorem int_input (t : ℝ) (ht : 1 ≤ t) : ∫ s in (0 : ℝ)..t, input s = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold input
  rw [integral_indicator_const _ measurableSet_Ioc]
  have : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc 0 t = Set.Ioc 0 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, h.1, by linarith [h.2]⟩
  simp [measureReal_def, Measure.restrict_apply measurableSet_Ioc, this, Real.volume_Ioc]

end OMA.X_mo_298936

open OMA.X_mo_298936 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  refine ⟨fun ε hε => ⟨?_, fun t => kernel_deriv ε t, ?_⟩, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_298936.kernel]
  · intro f hf t ht
    have hF : IntervalIntegrable (fun s => |f s|) volume 0 t := hf.abs.intervalIntegrable
    rw [norm_prod_le_iff]
    constructor
    · refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs => ?_) hF
      rw [Real.norm_eq_abs, abs_mul]
      have := (comp_bound ε hε t ht s hs).1
      nlinarith [abs_nonneg (f s)]
    · refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs => ?_) hF
      rw [Real.norm_eq_abs, abs_mul]
      have := (comp_bound ε hε t ht s hs).2
      nlinarith [abs_nonneg (f s)]
  · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  · rw [input_abs]
    unfold OMA.S_mo_298936.input
    rw [integral_indicator_const _ measurableSet_Ioc]
    have : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioc 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, h.1⟩
    simp [measureReal_def, Measure.restrict_apply measurableSet_Ioc, this, Real.volume_Ioc]
  · intro K
    set t : ℝ := 3 * |K| + 2 with htdef
    have ht1 : 1 < t := by have := abs_nonneg K; linarith
    have htpos : 0 < t := by linarith
    refine ⟨1 / t, t, by positivity, ht1, ?_⟩
    set c : ℝ := (t - 1) * Real.exp (-1) with hcdef
    have hcont : ContinuousOn (fun s => (OMA.S_mo_298936.kernel (1 / t) (t - s)).1) (Set.uIcc 0 t) := by
      apply Continuous.continuousOn
      simp only [OMA.S_mo_298936.kernel]
      fun_prop
    have hII : IntervalIntegrable OMA.S_mo_298936.input volume 0 t := input_int.intervalIntegrable
    have hmono : ∫ s in (0 : ℝ)..t, OMA.S_mo_298936.input s * c ≤
        ∫ s in (0 : ℝ)..t, OMA.S_mo_298936.input s *
          (OMA.S_mo_298936.kernel (1 / t) (t - s)).1 := by
      apply intervalIntegral.integral_mono_on htpos.le (hII.mul_const c) (hII.mul_continuousOn hcont)
      intro s hs
      unfold OMA.S_mo_298936.input
      by_cases h : s ∈ Set.Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem h, one_mul, OMA.S_mo_298936.kernel]
        have h1 : t - 1 ≤ t - s := by linarith [h.2]
        have h2 : Real.exp (-1) ≤ Real.exp (-(1 / t) * (t - s)) := by
          apply Real.exp_le_exp.mpr
          have : (1 / t) * (t - s) ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one htpos]; linarith [h.1]
          linarith
        have h3 : 0 ≤ t - 1 := by linarith
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
      · simp [Set.indicator_of_notMem h]
    rw [intervalIntegral.integral_mul_const, int_input t ht1.le, one_mul] at hmono
    have hexp : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      apply inv_strictAnti₀ (Real.exp_pos 1)
      have := Real.exp_one_lt_d9
      linarith
    have hcK : K < c := by
      rw [hcdef]
      have : t - 1 = 3 * |K| + 1 := by rw [htdef]; ring
      rw [this]
      have hK := le_abs_self K
      have hK0 := abs_nonneg K
      nlinarith
    calc K < c := hcK
      _ ≤ _ := hmono
      _ ≤ |(OMA.S_mo_298936.response (1 / t) OMA.S_mo_298936.input t).1| := le_abs_self _
      _ ≤ ‖OMA.S_mo_298936.response (1 / t) OMA.S_mo_298936.input t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_fst_le _
