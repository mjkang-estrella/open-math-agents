import OMAStatements.S_mo_260077

open Real intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_260077.main := by
  refine ⟨-1/3,0,?_⟩
  let s (t : ℝ) := sin (2*π*t)
  let h (t : ℝ) := sin (6*π*t)
  let f (t : ℝ) := s t-h t/3
  have cube (t) : f t = 4/3*(s t)^3 := by
    dsimp [f,s,h]
    rw [show 6*π*t=3*(2*π*t) by ring,sin_three_mul]; ring
  have split (g : ℝ → ℝ) (hg : Continuous g)
      (h₀ : ∀ t ∈ Set.Icc 0 (1/2:ℝ), 0 ≤ g t)
      (h₁ : ∀ t ∈ Set.Icc (1/2:ℝ) 1, g t ≤ 0) :
      (∫ t in (0:ℝ)..1, |g t|) = (∫ t in (0:ℝ)..1/2, g t) - ∫ t in (1/2:ℝ)..1, g t := by
    rw [← integral_add_adjacent_intervals (b := (1/2:ℝ)) (hg.abs.intervalIntegrable ..) (hg.abs.intervalIntegrable ..)]
    have e₀ : (∫ t in (0:ℝ)..1/2, |g t|) = ∫ t in (0:ℝ)..1/2, g t := by
      apply integral_congr
      rw [Set.uIcc_of_le (by norm_num)]
      exact fun t ht => abs_of_nonneg (h₀ t ht)
    have e₁ : (∫ t in (1/2:ℝ)..1, |g t|) = ∫ t in (1/2:ℝ)..1, -g t := by
      apply integral_congr
      rw [Set.uIcc_of_le (by norm_num)]
      exact fun t ht => abs_of_nonpos (h₁ t ht)
    rw [e₀,e₁,integral_neg]; ring
  have s₀ (t : ℝ) (ht : t ∈ Set.Icc 0 (1/2:ℝ)) : 0 ≤ s t :=
    sin_nonneg_of_nonneg_of_le_pi (by nlinarith [mul_nonneg pi_pos.le ht.1]) (by nlinarith [mul_le_mul_of_nonneg_left ht.2 pi_pos.le])
  have s₁ (t : ℝ) (ht : t ∈ Set.Icc (1/2:ℝ) 1) : s t ≤ 0 := by
    dsimp [s]
    rw [← Real.sin_sub_two_pi (2*π*t)]
    apply sin_nonpos_of_nonpos_of_neg_pi_le <;> nlinarith [mul_le_mul_of_nonneg_left ht.1 pi_pos.le,mul_le_mul_of_nonneg_left ht.2 pi_pos.le]
  have cs : Continuous s := by dsimp [s]; fun_prop
  have ch : Continuous h := by dsimp [h]; fun_prop
  have cf : Continuous f := cs.sub (ch.div_const 3)
  have eq (t : ℝ) : sin (2*π*t) + -1/3*sin (6*π*t) + 0*sin (10*π*t) = f t := by dsimp [f,s,h]; ring
  simp_rw [eq]
  rw [split f cf (fun t ht => by rw [cube]; have := s₀ t ht; positivity)
    (fun t ht => by rw [cube]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Odd.pow_nonpos (by decide : Odd 3) (s₁ t ht))),
    split s cs s₀ s₁]
  have int (a b : ℝ) : (∫ t in a..b, h t) = (-cos (6*π*b)+cos (6*π*a))/(6*π) := by
    have deriv (t : ℝ) : HasDerivAt (fun x : ℝ => -cos (6*π*x)/(6*π)) (h t) t := by
      convert (((Real.hasDerivAt_cos (6*π*t)).comp t ((hasDerivAt_id t).const_mul (6*π))).neg.div_const (6*π)) using 1
      all_goals try dsimp [h]
      all_goals try field_simp
      all_goals first | rfl | ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => deriv t) (ch.intervalIntegrable ..)]
    ring
  dsimp only [f]
  rw [integral_sub (cs.intervalIntegrable ..) ((ch.div_const 3).intervalIntegrable ..),
    integral_sub (cs.intervalIntegrable ..) ((ch.div_const 3).intervalIntegrable ..),
    integral_div,integral_div,int,int]
  rw [show 6*π*(1/2)=π+2*π by ring,show 6*π*1=3*(2*π) by ring]
  rw [show cos (3*(2*π))=1 from Real.cos_nat_mul_two_pi 3]
  norm_num [Real.cos_add]
  <;> field_simp <;> linarith [Real.pi_pos]
