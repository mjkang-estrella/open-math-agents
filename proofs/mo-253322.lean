import OMAStatements.S_mo_253322

open OMA.S_mo_253322

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  constructor
  · intro E _ _ h hd hp
    constructor
    · intro hform
      have hzero (z : E) : fderiv ℝ h z = 0 := by
        ext v
        have hr := congrArg Complex.re (hform z v)
        simp only [chernForm, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hr
        exact (div_eq_zero_iff.mp hr).resolve_right (mul_ne_zero (by norm_num) (hp z).ne')
      exact ⟨h 0, fun z => is_const_of_fderiv_eq_zero hd hzero z 0⟩
    · rintro ⟨c, hc⟩ z v
      rw [show h = fun _ => c from funext hc]
      simp [chernForm]
  · let h : ℂ → ℝ := fun z => Real.exp (Complex.reCLM z)
    have hd : HasFDerivAt h Complex.reCLM 0 := by
      simpa only [h, Function.comp_def, map_zero, Real.exp_zero, one_smul] using
        (Real.hasDerivAt_exp (Complex.reCLM (0 : ℂ))).comp_hasFDerivAt
        (0 : ℂ) Complex.reCLM.hasFDerivAt
    refine ⟨h, Complex.reCLM.contDiff.exp, fun z => Real.exp_pos _, 0, 1, ?_⟩
    intro hz
    have hr := congrArg Complex.re hz
    simp only [chernForm, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, hd.fderiv] at hr
    norm_num [h] at hr
