import OMAStatements.S_mo_479591

open Set

namespace OMA.X_mo_479591

private noncomputable def circle (a t : ℝ) : ℝ × ℝ :=
  (Real.cos (a*t), Real.sin (a*t))

private theorem circle_smooth (a : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (circle a) := by
  unfold circle
  fun_prop

private theorem circle_deriv (a t : ℝ) :
    deriv (circle a) t = (-(a*Real.sin (a*t)), a*Real.cos (a*t)) := by
  have h : HasDerivAt (fun x : ℝ => a*x) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hx := h.cos
  have hy := h.sin
  unfold circle
  simpa [mul_comm] using (hx.prodMk hy).deriv

private theorem circle_period (a : ℝ) (ha : a = 2*Real.pi ∨ a = 4*Real.pi) (t : ℝ) :
    circle a (t+1) = circle a t := by
  unfold circle
  rw [mul_add,mul_one]
  rcases ha with rfl | rfl
  · simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [show 4*Real.pi*t + 4*Real.pi = (4*Real.pi*t + 2*Real.pi) + 2*Real.pi by ring]
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem one_form (a : ℝ) :
    (∫ t in (0:ℝ)..1, (-(circle a t).2 * (deriv (circle a) t).1 +
      (circle a t).1 * (deriv (circle a) t).2)) = a := by
  have h (t : ℝ) : -(circle a t).2 * (deriv (circle a) t).1 +
      (circle a t).1 * (deriv (circle a) t).2 = a := by
    rw [circle_deriv]
    dsimp [circle]
    linear_combination a * Real.sin_sq_add_cos_sq (a*t)
  simp_rw [h, intervalIntegral.integral_const, sub_zero, one_smul]

end OMA.X_mo_479591

open OMA.X_mo_479591 in
theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  let x := circle (2*Real.pi)
  let y := circle (4*Real.pi)
  have hxy (t : ℝ) : y t = x (2*t) := by
    unfold x y circle
    rw [show 4*Real.pi*t = 2*Real.pi*(2*t) by ring]
  refine ⟨x,y,circle_smooth _,circle_smooth _,circle_period _ (Or.inl rfl),
    circle_period _ (Or.inr rfl),?_,fun p => -p.2,Prod.fst,by fun_prop,by fun_prop,?_⟩
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨t/2, ⟨by linarith [ht.1],by linarith [ht.2]⟩, ?_⟩
      rw [hxy,show 2*(t/2)=t by ring]
    · rintro ⟨t,ht,rfl⟩
      by_cases h : t ≤ 1/2
      · exact ⟨2*t,⟨by linarith [ht.1],by linarith⟩,(hxy t).symm⟩
      · have hp := circle_period (2*Real.pi) (Or.inl rfl) (2*t-1)
        refine ⟨2*t-1,⟨by linarith,by linarith [ht.2]⟩,?_⟩
        rw [show 2*t-1+1=2*t by ring] at hp
        exact hp.symm.trans (hxy t).symm
  · change |(∫ t in (0:ℝ)..1, (-(circle (2*Real.pi) t).2 *
          (deriv (circle (2*Real.pi)) t).1 +
          (circle (2*Real.pi) t).1 * (deriv (circle (2*Real.pi)) t).2))| ≠
        |(∫ t in (0:ℝ)..1, (-(circle (4*Real.pi) t).2 *
          (deriv (circle (4*Real.pi)) t).1 +
          (circle (4*Real.pi) t).1 * (deriv (circle (4*Real.pi)) t).2))|
    rw [one_form, one_form, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
