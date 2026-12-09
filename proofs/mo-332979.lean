import OMAStatements.S_mo_332979

open OMA.S_mo_332979

noncomputable section

private def turn (c t : ℝ) : ℂ :=
  Complex.exp (((c * t : ℝ) : ℂ) * Complex.I)

private theorem turn_zero (c : ℝ) : turn c 0 = 1 := by
  simp [turn]

private theorem turn_add (c s t : ℝ) :
    turn c (s + t) = turn c s * turn c t := by
  simp [turn, mul_add, add_mul, Complex.exp_add]

private theorem turn_sub_speed (c d t : ℝ) :
    turn (c - d) t = turn c t * star (turn d t) := by
  simp [turn, sub_eq_add_neg, add_mul, Complex.exp_add, ← Complex.exp_conj]

private theorem square_turn_mul (c t : ℝ) (z : ℂ) :
    square (turn c t * z) = square z := by
  rw [square, Complex.normSq_mul, Complex.normSq_eq_norm_sq, turn,
    Complex.norm_exp_ofReal_mul_I, one_pow, one_mul, square]

private theorem turn_deriv (c t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => turn c s * z) ((c : ℂ) * Complex.I * (turn c t * z)) t := by
  have h := (((hasDerivAt_id t).const_mul c).ofReal_comp.mul_const Complex.I).cexp.mul_const z
  convert h using 1 <;> first | rfl | (simp only [turn, id_eq, mul_one]; ring)

private theorem turn_eq_one (c t : ℝ) :
    turn c t = 1 ↔ ∃ k : ℤ, c * t = (k : ℝ) * (2 * Real.pi) := by
  rw [turn, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k, ?_⟩
    simpa [Complex.mul_re, Complex.mul_im, mul_assoc] using congrArg Complex.im h
  · rintro ⟨k, h⟩
    refine ⟨k, ?_⟩
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, mul_assoc, h]

private def sphereField (w : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  ((w : ℂ) * Complex.I * q.1, 0)

private def baseTurn (w t : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (turn w t * q.1, q.2)

private theorem baseTurn_zero (w : ℝ) (q : ℂ × ℝ) : baseTurn w 0 q = q := by
  simp [baseTurn, turn_zero]

private theorem baseTurn_add (w s t : ℝ) (q : ℂ × ℝ) :
    baseTurn w (s + t) q = baseTurn w s (baseTurn w t q) := by
  simp [baseTurn, turn_add, mul_assoc]

private theorem baseTurn_deriv (w t : ℝ) (q : ℂ × ℝ) :
    HasDerivAt (fun s => baseTurn w s q) (sphereField w (baseTurn w t q)) t :=
  (turn_deriv w t q.1).prodMk (hasDerivAt_const t q.2)

private theorem baseTurn_sphere (w t : ℝ) {q : ℂ × ℝ} (hq : q ∈ sphere2) :
    baseTurn w t q ∈ sphere2 := by
  simpa [sphere2, baseTurn, square_turn_mul] using hq

private def pairTurn (c d t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (turn c t * p.1, turn d t * p.2)

private theorem pairTurn_zero (c d : ℝ) (p : ℂ × ℂ) : pairTurn c d 0 p = p := by
  simp [pairTurn, turn_zero]

private theorem pairTurn_add (c d s t : ℝ) (p : ℂ × ℂ) :
    pairTurn c d (s + t) p = pairTurn c d s (pairTurn c d t p) := by
  simp [pairTurn, turn_add, mul_assoc]

private theorem pairTurn_deriv (c d t : ℝ) (p : ℂ × ℂ) :
    HasDerivAt (fun s => pairTurn c d s p)
      ((c : ℂ) * Complex.I * (pairTurn c d t p).1,
       (d : ℂ) * Complex.I * (pairTurn c d t p).2) t :=
  (turn_deriv c t p.1).prodMk (turn_deriv d t p.2)

private theorem hopf_pairTurn (c d t : ℝ) (p : ℂ × ℂ) :
    hopf (pairTurn c d t p) = baseTurn (c - d) t (hopf p) := by
  apply Prod.ext
  · simp only [hopf, pairTurn, baseTurn, star_mul, turn_sub_speed]
    ring
  · simp [hopf, pairTurn, baseTurn, square_turn_mul]

private theorem hopf_sphere (p : ℂ × ℂ) (hp : p ∈ sphere3) : hopf p ∈ sphere2 := by
  change square p.1 + square p.2 = 1 at hp
  change square (2 * p.1 * star p.2) + (square p.1 - square p.2) ^ 2 = 1
  simp only [square, Complex.normSq_mul] at hp ⊢
  norm_num
  nlinarith [congrArg (fun x : ℝ => x ^ 2) hp]

private theorem square_smooth : ContDiff ℝ ⊤ square := by
  change ContDiff ℝ ⊤ (fun z : ℂ => Complex.normSq z)
  simp only [Complex.normSq_apply]
  have hr : ContDiff ℝ ⊤ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ⊤ Complex.im := Complex.imCLM.contDiff
  exact (hr.mul hr).add (hi.mul hi)

private theorem hopf_smooth : ContDiff ℝ ⊤ hopf := by
  change ContDiff ℝ ⊤ (fun p : ℂ × ℂ =>
    (2 * p.1 * star p.2, square p.1 - square p.2))
  have hs := square_smooth
  have hc : ContDiff ℝ ⊤ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  exact ((contDiff_const.mul contDiff_fst).mul (hc.comp contDiff_snd)).prodMk
    ((hs.comp contDiff_fst).sub (hs.comp contDiff_snd))

private theorem central_diff (z : ℂ) : DifferentiableAt ℝ central z := by
  have ha : 0 < 1 + square z := by
    have := Complex.normSq_nonneg z
    change 0 ≤ square z at this
    linarith
  have hs : DifferentiableAt ℝ (fun u : ℂ => Real.sqrt (1 + square u)) z :=
    ((differentiableAt_const 1).add (square_smooth.differentiable (by simp) z)).sqrt ha.ne'
  have hr := hs.inv (Real.sqrt_pos.2 ha).ne'
  have hc : DifferentiableAt ℝ (fun u : ℂ => (((Real.sqrt (1 + square u))⁻¹ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hr
  have hi : DifferentiableAt ℝ (fun u : ℂ => u) z := differentiableAt_id
  unfold central
  simpa only [div_eq_mul_inv, Complex.ofReal_inv, Pi.mul_apply, Pi.inv_apply] using (hi.mul hc).prodMk hr

private theorem central_turn (w t : ℝ) (z : ℂ) :
    central (turn w t * z) = baseTurn w t (central z) := by
  simp [central, baseTurn, square_turn_mul, mul_div_assoc]

private theorem compactified (w : ℝ) (z : ℂ) :
    sphereField w (central z) = fderiv ℝ central z ((w : ℂ) * Complex.I * z) ∧
    sphereField w (-central z) = -fderiv ℝ central z ((w : ℂ) * Complex.I * z) := by
  have hb := baseTurn_deriv w 0 (central z)
  rw [baseTurn_zero] at hb
  have hc := (central_diff z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (turn_deriv w 0 z) (by rw [turn_zero, one_mul])
  simp only [turn_zero, one_mul] at hc
  have hfun : central ∘ (fun s => turn w s * z) = fun s => baseTurn w s (central z) :=
    funext fun t => central_turn w t z
  rw [hfun] at hc
  have h := hb.unique hc
  refine ⟨h, ?_⟩
  rw [← h]
  simp [sphereField]

private theorem radius_dot (z : ℂ) (c : ℝ) :
    (star z * ((c : ℂ) * Complex.I * z)).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem vertical_dot (z : ℂ) (c : ℝ) :
    (star (Complex.I * z) * ((c : ℂ) * Complex.I * z)).re = c * square z := by
  simp [square, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private def speed1 (w : ℝ) (p : ℂ × ℂ) : ℝ := 1 + w * square p.2

private def speed2 (w : ℝ) (p : ℂ × ℂ) : ℝ := 1 - w * square p.1

private def liftedField (w : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((speed1 w p : ℂ) * Complex.I * p.1, (speed2 w p : ℂ) * Complex.I * p.2)

private theorem horizontal_formula (w : ℝ) (p : ℂ × ℂ) :
    liftedField w p - vertical p =
      (((w * square p.2 : ℝ) : ℂ) * Complex.I * p.1,
        ((-w * square p.1 : ℝ) : ℂ) * Complex.I * p.2) := by
  apply Prod.ext <;>
    simp [liftedField, vertical, speed1, speed2] <;> ring

private theorem difference_speeds (w : ℝ) (p : ℂ × ℂ) (hp : p ∈ sphere3) :
    speed1 w p - speed2 w p = w := by
  change square p.1 + square p.2 = 1 at hp
  simp only [speed1, speed2]
  linear_combination w * hp

private theorem horizontal_projects (w : ℝ) (p : ℂ × ℂ) (hp : p ∈ sphere3) :
    fderiv ℝ hopf p (liftedField w p - vertical p) = sphereField w (hopf p) := by
  have hdiff := difference_speeds w p hp
  simp only [speed1, speed2] at hdiff
  let c := w * square p.2
  let d := -w * square p.1
  have hcd : c - d = w := by
    dsimp only [c, d]
    linear_combination hdiff
  have hpath := pairTurn_deriv c d 0 p
  rw [pairTurn_zero] at hpath
  have hh := (hopf_smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hpath (pairTurn_zero c d p).symm
  have hfun : hopf ∘ (fun t => pairTurn c d t p) = fun t => baseTurn w t (hopf p) :=
    funext fun t => by rw [Function.comp_apply, hopf_pairTurn, hcd]
  rw [hfun] at hh
  have hb := baseTurn_deriv w 0 (hopf p)
  rw [baseTurn_zero] at hb
  rw [horizontal_formula]
  exact hh.unique hb

private def liftedFlow (w t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  pairTurn (speed1 w p) (speed2 w p) t p

private theorem liftedFlow_spec (w : ℝ) (p : ℂ × ℂ) (hp : p ∈ sphere3) :
    liftedFlow w 0 p = p ∧
      (∀ s t, liftedFlow w (s + t) p = liftedFlow w s (liftedFlow w t p)) ∧
      (∀ t, liftedFlow w t p ∈ sphere3 ∧
        HasDerivAt (fun s => liftedFlow w s p) (liftedField w (liftedFlow w t p)) t) := by
  have h₁ (t : ℝ) : speed1 w (liftedFlow w t p) = speed1 w p := by
    simp [speed1, liftedFlow, pairTurn, square_turn_mul]
  have h₂ (t : ℝ) : speed2 w (liftedFlow w t p) = speed2 w p := by
    simp [speed2, liftedFlow, pairTurn, square_turn_mul]
  refine ⟨pairTurn_zero _ _ _, ?_, ?_⟩
  · intro s t
    have h := pairTurn_add (speed1 w p) (speed2 w p) s t p
    change liftedFlow w (s + t) p =
      pairTurn (speed1 w (liftedFlow w t p)) (speed2 w (liftedFlow w t p)) s (liftedFlow w t p)
    rw [h₁, h₂]
    exact h
  · intro t
    constructor
    · simpa [sphere3, liftedFlow, pairTurn, square_turn_mul] using hp
    · rw [liftedField, h₁, h₂]
      exact pairTurn_deriv (speed1 w p) (speed2 w p) t p

private theorem irrational_return (p : ℂ × ℂ) (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0)
    (T : ℝ) (hT : T ≠ 0) : pairTurn (Real.sqrt 2) (-1) T p ≠ p := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change turn (Real.sqrt 2) T * p.1 = p.1 at h₁
  change turn (-1) T * p.2 = p.2 at h₂
  obtain ⟨m, hm⟩ := (turn_eq_one _ _).mp (mul_right_cancel₀ hp₁ (h₁.trans (one_mul _).symm))
  obtain ⟨n, hn⟩ := (turn_eq_one _ _).mp (mul_right_cancel₀ hp₂ (h₂.trans (one_mul _).symm))
  have hnR : (n : ℝ) ≠ 0 := by
    intro hz
    rw [hz] at hn
    apply hT
    linarith
  have hk : 2 * Real.pi ≠ 0 := by positivity
  have hr : Real.sqrt 2 * (n : ℝ) * (2 * Real.pi) = -(m : ℝ) * (2 * Real.pi) := by
    calc
      _ = Real.sqrt 2 * ((n : ℝ) * (2 * Real.pi)) := by ring
      _ = -(Real.sqrt 2 * T) := by rw [← hn]; ring
      _ = _ := by rw [hm]; ring
  have he := mul_right_cancel₀ hk hr
  apply irrational_sqrt_two
  refine ⟨-(m : ℚ) / (n : ℚ), ?_⟩
  push_cast
  exact ((eq_div_iff hnR).mpr he).symm

theorem OMA.solution : type_of% @OMA.S_mo_332979.main := by
  let w : ℝ := 1 + Real.sqrt 2
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hroot : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hw : 2 < w := by dsimp [w]; linarith
  have hw₀ : 0 < w := by linarith
  let a : ℝ := 2 / w
  have ha₀ : 0 < a := div_pos (by norm_num) hw₀
  have ha₁ : a < 1 := (div_lt_iff₀ hw₀).mpr (by simpa using hw)
  have hba : 0 < 1 - a := sub_pos.mpr ha₁
  have hwa : w * a = 2 := by
    dsimp [a]
    field_simp [hw₀.ne']
  let p₀ : ℂ × ℂ := ((Real.sqrt a : ℂ), (Real.sqrt (1 - a) : ℂ))
  have hp₁ : square p₀.1 = a := by
    simp [p₀, square, Complex.normSq_apply, ← pow_two, Real.sq_sqrt ha₀.le]
  have hp₂ : square p₀.2 = 1 - a := by
    simp [p₀, square, Complex.normSq_apply, ← pow_two, Real.sq_sqrt hba.le]
  have hp₀ : p₀ ∈ sphere3 := by
    change square p₀.1 + square p₀.2 = 1
    rw [hp₁, hp₂]
    ring
  let q₀ := hopf p₀
  have hq₀ := hopf_sphere p₀ hp₀
  let γ (t : ℝ) := baseTurn w t q₀
  refine ⟨w, hw₀.ne', sphereField w, liftedField w, γ, liftedFlow w, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sphereField
    fun_prop
  · have hs := square_smooth
    have h₁ : ContDiff ℝ ⊤ (speed1 w) := by unfold speed1; fun_prop
    have h₂ : ContDiff ℝ ⊤ (speed2 w) := by unfold speed2; fun_prop
    have hc₁ : ContDiff ℝ ⊤ (fun p => (speed1 w p : ℂ)) := Complex.ofRealCLM.contDiff.comp h₁
    have hc₂ : ContDiff ℝ ⊤ (fun p => (speed2 w p : ℂ)) := Complex.ofRealCLM.contDiff.comp h₂
    exact ((hc₁.mul contDiff_const).mul contDiff_fst).prodMk
      ((hc₂.mul contDiff_const).mul contDiff_snd)
  · exact compactified w
  · intro q _
    simp only [dot2, sphereField, radius_dot, mul_zero, add_zero]
  · intro p hp
    refine ⟨hopf_sphere p hp, ?_, ?_, horizontal_projects w p hp⟩
    · simp only [dot3, liftedField, radius_dot, add_zero]
    · rw [horizontal_formula]
      simp only [dot3, vertical, vertical_dot]
      ring
  · intro t
    exact ⟨baseTurn_sphere w t hq₀, baseTurn_deriv w t q₀⟩
  · refine ⟨2 * Real.pi / w, div_pos (by positivity) hw₀, ?_⟩
    have hturn : turn w (2 * Real.pi / w) = 1 := by
      apply (turn_eq_one _ _).mpr
      refine ⟨1, ?_⟩
      push_cast
      field_simp [hw₀.ne']
    intro t
    simp [γ, baseTurn, turn_add, hturn]
  · by_contra! hc
    have hf : γ = Function.const ℝ (γ 0) := funext hc
    have hd : HasDerivAt γ 0 0 := by
      rw [hf]
      exact hasDerivAt_const _ _
    have hz := (baseTurn_deriv w 0 q₀).unique hd
    have hz₁ := congrArg Prod.fst hz
    change (w : ℂ) * Complex.I * (baseTurn w 0 q₀).1 = 0 at hz₁
    rw [baseTurn_zero] at hz₁
    have hq₁ : q₀.1 ≠ 0 := by
      change 2 * (Real.sqrt a : ℂ) * star (Real.sqrt (1 - a) : ℂ) ≠ 0
      simp [ne_of_gt (Real.sqrt_pos.2 ha₀), ne_of_gt (Real.sqrt_pos.2 hba)]
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hw₀.ne') Complex.I_ne_zero) hq₁) hz₁
  · exact liftedFlow_spec w
  · intro p hp hγ
    obtain ⟨t₀, ht₀⟩ := hγ
    have hproj (t : ℝ) : hopf (liftedFlow w t p) = baseTurn w t (hopf p) := by
      rw [liftedFlow, hopf_pairTurn, difference_speeds w p hp]
    refine ⟨?_, ?_⟩
    · intro t
      refine ⟨t + t₀, ?_⟩
      rw [hproj, ← ht₀]
      exact baseTurn_add w t t₀ q₀
    · have hh := congrArg Prod.snd ht₀
      change square p₀.1 - square p₀.2 = square p.1 - square p.2 at hh
      rw [hp₁, hp₂] at hh
      change square p.1 + square p.2 = 1 at hp
      have hpa : square p.1 = a := by linarith
      have hpb : square p.2 = 1 - a := by linarith
      have hn₁ : p.1 ≠ 0 := by
        intro hz
        simp [square, hz] at hpa
        linarith
      have hn₂ : p.2 ≠ 0 := by
        intro hz
        simp [square, hz] at hpb
        linarith
      have hc : speed1 w p = Real.sqrt 2 := by
        rw [speed1, hpb, mul_sub, mul_one, hwa]
        dsimp [w]
        ring
      have hd : speed2 w p = -1 := by rw [speed2, hpa, hwa]; norm_num
      intro T hT
      rw [liftedFlow, hc, hd]
      exact irrational_return p hn₁ hn₂ T hT
