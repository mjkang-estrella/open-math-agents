import OMAStatements.S_mo_375812

namespace OMA.X_mo_375812

open Complex

noncomputable def F (z : ℂ) : ℂ := exp ((z.re : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * I)

theorem theta_bound (y : ℝ) : -Real.pi < 2 * Real.arctan y ∧ 2 * Real.arctan y < Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  constructor <;> linarith

theorem mk_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp
theorem mk_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp
theorem n_re (n : ℤ) (x : ℝ) : ((n : ℂ) * (2 * (x : ℂ) * I)).re = 0 := by simp
theorem n_im (n : ℤ) (x : ℝ) : ((n : ℂ) * (2 * (x : ℂ) * I)).im = n * (2 * x) := by simp

theorem F_re (z : ℂ) : (F z).re = Real.exp z.re * Real.cos (2 * Real.arctan z.im) := by
  rw [F, exp_re, mk_re, mk_im]

theorem F_im (z : ℂ) : (F z).im = Real.exp z.re * Real.sin (2 * Real.arctan z.im) := by
  rw [F, exp_im, mk_re, mk_im]

theorem F_cont : Continuous F := by
  unfold F
  fun_prop

theorem F_inj : Function.Injective F := by
  intro z w h
  unfold F at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  have hre := congrArg re hn
  have him := congrArg im hn
  rw [mk_re, add_re, mk_re, n_re, add_zero] at hre
  rw [mk_im, add_im, mk_im, n_im] at him
  have bz := theta_bound z.im
  have bw := theta_bound w.im
  have hpi := Real.pi_pos
  have h1 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
  have h2 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith
  have h3 : (n : ℝ) < 1 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  have h4 : -1 < (n : ℝ) := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  have hn0 : n = 0 := by
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  subst hn0
  have : Real.arctan z.im = Real.arctan w.im := by push_cast at him; linarith
  exact Complex.ext hre (Real.arctan_injective this)

theorem F_range : Set.range F = slitPlane := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    rw [mem_slitPlane_iff, F_re, F_im]
    have b := theta_bound z.im
    by_cases hs : Real.sin (2 * Real.arctan z.im) = 0
    · left
      have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt b.1 b.2).mp hs
      rw [h0, Real.cos_zero, mul_one]
      exact Real.exp_pos _
    · right
      exact mul_ne_zero (Real.exp_pos _).ne' hs
  · intro hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have harg : arg w ≠ Real.pi := (mem_slitPlane_iff_arg.mp hw).1
    have ha1 := neg_pi_lt_arg w
    have ha2 : arg w < Real.pi := lt_of_le_of_ne (arg_le_pi w) harg
    refine ⟨(Real.log ‖w‖ : ℂ) + (Real.tan (arg w / 2) : ℂ) * I, ?_⟩
    unfold F
    have hre := mk_re (Real.log ‖w‖) (Real.tan (arg w / 2))
    have him := mk_im (Real.log ‖w‖) (Real.tan (arg w / 2))
    rw [hre, him, Real.arctan_tan (by linarith) (by linarith)]
    conv_rhs => rw [← exp_log hw0]
    congr 1
    apply Complex.ext <;> simp [log_re, log_im] <;> ring

end OMA.X_mo_375812

open Complex OMA.X_mo_375812 in
theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  refine ⟨F, F_cont, F_inj, ?_, F_range, ?_⟩
  · unfold DenseRange
    rw [F_range, Metric.dense_iff]
    intro w r hr
    by_cases hw : w ∈ slitPlane
    · exact ⟨w, Metric.mem_ball_self hr, hw⟩
    · refine ⟨w + ((r / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq]
        simp only [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by linarith)]
        linarith
      · rw [mem_slitPlane_iff] at hw ⊢
        push_neg at hw
        right
        simp [hw.2]
        exact hr.ne'
  · intro hp
    have hK : IsCompact (F ⁻¹' Metric.closedBall 0 1) :=
      hp.isCompact_preimage (isCompact_closedBall 0 1)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    have hmem : ((-(|R| + 1) : ℝ) : ℂ) ∈ F ⁻¹' Metric.closedBall 0 1 := by
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      unfold F
      simp only [ofReal_re, ofReal_im, Real.arctan_zero, mul_zero, ofReal_zero, zero_mul, add_zero]
      rw [norm_exp_ofReal]
      apply Real.exp_le_one_iff.mpr
      linarith [abs_nonneg R]
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs] at this
    rw [abs_of_neg (by linarith [abs_nonneg R])] at this
    linarith [le_abs_self R]
