import OMAStatements.S_arxiv_2010_01458

open MeasureTheory

open OMA.S_arxiv_2010_01458 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  set c : ℝ := a⁻¹ * ξ with hc
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hac : (a : ℂ) * (c : ℂ) = (ξ : ℂ) := by
    rw [hc]; push_cast; field_simp
  have hint : ∫ b : ℝ, σ (c + b) * Complex.exp (-(a : ℂ) * b * Complex.I) =
      Complex.exp ((ξ : ℂ) * Complex.I) *
        ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) := by
    rw [← integral_add_left_eq_self (fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) c,
      ← integral_const_mul]
    congr 1
    funext b
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination Complex.I * hac
  rw [hint]
  have hF' : ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) =
      2 * (Real.pi : ℂ) * activationFourier σ a := by
    unfold activationFourier
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hF']
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp
