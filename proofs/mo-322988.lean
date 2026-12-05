import OMAStatements.S_mo_322988

open MeasureTheory ProbabilityTheory OMA.S_mo_322988
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  constructor
  · intro Ω _ μ X hμ hX hs i j k l h
    have hh := congrFun (congrFun (hs ((i.val:ℤ)-k.val)) k) l
    change covariance (X ((i.val:ℤ)-k.val+k.val)) (X ((i.val:ℤ)-k.val+l.val)) μ =
      covariance (X (0+k.val)) (X (0+l.val)) μ at hh
    rw [sub_add_cancel,show (i.val:ℤ)-k.val+l.val = j.val by omega,zero_add,zero_add] at hh
    simpa [windowCovariance] using hh
  · let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true
    have hμ : IsProbabilityMeasure μ := ⟨by
      rw [show μ Set.univ = (1/2:ℝ≥0∞)+(1/2:ℝ≥0∞) by simp [μ,Measure.smul_apply,smul_eq_mul]]
      exact ENNReal.add_halves 1⟩
    letI := hμ
    let X (t : ℤ) (b : Bool) : ℝ := if (t=2) = (b=true) then -1 else 1
    have hm (t : ℤ) : Measurable (X t) := Measurable.of_discrete
    have hLp (t : ℤ) : MemLp (X t) 2 μ :=
      MemLp.of_bound (hm t).aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun b => by
        unfold X
        split <;> norm_num))
    have hInt (f : Bool → ℝ) : (∫ b, f b ∂μ) = (f false+f true)/2 := by
      unfold μ
      rw [integral_add_measure,integral_smul_measure,integral_smul_measure,
        integral_dirac,integral_dirac,ENNReal.toReal_div]
      · norm_num
        ring
      · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
      · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hmean (t : ℤ) : ∫ b, X t b ∂μ = 0 := by
      rw [hInt]
      by_cases h : t=2 <;> norm_num [X,h]
    have hv (t : ℤ) : covariance (X t) (X t) μ = 1 := by
      rw [covariance_eq_sub (hLp t) (hLp t)]
      simp only [hmean,mul_zero,sub_zero,hInt]
      by_cases h : t=2 <;> norm_num [X,h,Pi.mul_apply]
    have hlaw (t : ℤ) : μ.map (X t) = μ.map (X 0) := by
      simp only [μ,Measure.map_add _ _ (hm _),Measure.map_smul,Measure.map_dirac' (hm _)]
      by_cases h : t=2 <;> norm_num [X,h,add_comm]
    refine ⟨Bool,inferInstance,μ,X,1,hμ,zero_lt_one,fun t => ⟨hLp t,hv t,hlaw t⟩,?_⟩
    intro h
    have he := h 0 1 1 2 (by decide)
    change covariance (X 0) (X 1) μ = covariance (X 1) (X 2) μ at he
    simp only [covariance_eq_sub (hLp 0) (hLp 1),covariance_eq_sub (hLp 1) (hLp 2),
      hmean,mul_zero,sub_zero,hInt] at he
    norm_num [X,Pi.mul_apply] at he
