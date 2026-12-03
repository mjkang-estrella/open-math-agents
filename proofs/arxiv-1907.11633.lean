import OMAStatements.S_arxiv_1907_11633

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  let u := |x|/ε
  have hu : 0 < u := div_pos (abs_pos.mpr hx) hε
  have hset : {y : ℝ | |x| > ε*y} = Iio u := by
    ext y
    change ε*y < |x| ↔ y < |x|/ε
    rw [lt_div_iff₀ hε,mul_comm]
  let g := fun y : ℝ => (1/x)*(2*y/(1+y^2)^2)
  let F := fun y : ℝ => -(1/x)*(1+y^2)⁻¹
  have hg : Continuous g := by
    dsimp [g]
    apply continuous_const.mul
    apply (continuous_const.mul continuous_id).div (by fun_prop)
    intro y
    have h : 0 < 1+y^2 := by positivity
    positivity
  have hder (y : ℝ) : HasDerivAt F (g y) y := by
    have h₁ : HasDerivAt (fun t : ℝ => 1+t^2) (2*y) y := by
      have hh := ((hasDerivAt_id y).pow 2).const_add 1
      change HasDerivAt (fun t : ℝ => 1+t^2) ((2:ℝ)*y^(2-1)*1) y at hh
      norm_num at hh
      exact hh.const_add 1
    have h₂ := (h₁.inv (show (1:ℝ)+y^2 ≠ 0 by positivity)).const_mul (-(1/x))
    convert h₂ using 1 <;> first | rfl | (simp [g, div_eq_mul_inv] <;> ring)
  have hint : ∫ y in Ioi (0 : ℝ), (Iio u).indicator g y = F u - F 0 := by
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y) (hg.intervalIntegrable 0 u)
  change 1/Real.pi*(x / (ε^2+x^2)) = _
  rw [hset,hint]
  congr 1
  have hq : u^2 = x^2/ε^2 := by simp [u,div_pow,sq_abs]
  dsimp [F]
  rw [hq]
  have hxx : 0 < ε^2+x^2 := by positivity
  have hpos : 0 < 1+x^2/ε^2 := by positivity
  field_simp
  <;> ring
