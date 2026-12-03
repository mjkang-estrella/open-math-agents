import OMAStatements.S_mo_490040

namespace OMA.P_mo_490040
open OMA.S_mo_490040 Matrix Complex
open scoped Matrix.Norms.Elementwise ComplexConjugate

private lemma path_formula {n : ℕ} (U A : Mat n) (g : ℝ) (i j : Fin n) (z : ℂ)
    (hz : z*conj z=1) (t : ℝ) :
    turn U A g i j z t = A + (g*(Real.sin t*Real.cos t)) • off U i j z +
      (g*Real.sin t^2) • (proj U j-proj U i) := by
  have trig : (Real.sin t : ℂ)^2+(Real.cos t : ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq t
  ext a b
  simp [turn,off,proj,outer,OMA.S_mo_490040.col,-Complex.ofReal_sin,-Complex.ofReal_cos,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Complex.real_smul,smul_eq_mul,map_add,map_mul]
  linear_combination (g : ℂ)*U a i*conj (U b i)*trig +
    (g : ℂ)*(Real.sin t : ℂ)^2*U a j*conj (U b j)*hz

private lemma second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (X H J : E) (g : ℝ) :
    let γ := fun t : ℝ => X+(g*(Real.sin t*Real.cos t)) • H+(g*Real.sin t^2) • J
    deriv (deriv (fun t => f (γ t))) 0 =
      g^2 * (fderiv ℝ (fderiv ℝ f) X H H) + 2*g * fderiv ℝ f X J := by
  intro γ
  let v := fun t : ℝ => (g*(Real.cos t^2-Real.sin t^2)) • H+
    (2*g*Real.sin t*Real.cos t) • J
  have dγ t : HasDerivAt γ (v t) t := by
    have h₁ := (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul g).smul_const H
    have h₂ := (((Real.hasDerivAt_sin t).pow 2).const_mul g).smul_const J
    convert (h₁.const_add X).add h₂ using 1 <;> first | rfl | (dsimp [v]; congr 1 <;> (congr 1 <;> ring))
  have dv : HasDerivAt v ((2*g) • J) 0 := by
    have h₁ := ((((Real.hasDerivAt_cos 0).pow 2).sub ((Real.hasDerivAt_sin 0).pow 2)).const_mul g).smul_const H
    have h₂ := ((((Real.hasDerivAt_sin 0).const_mul (2*g)).mul (Real.hasDerivAt_cos 0))).smul_const J
    convert h₁.add h₂ using 1 <;> simp [v,Real.sin_zero,Real.cos_zero] <;> rfl
  have dF := hf.differentiable (by norm_num)
  have dF' := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have D t : deriv (fun x => f (γ x)) t = fderiv ℝ f (γ t) (v t) :=
    ((dF (γ t)).hasFDerivAt.comp_hasDerivAt t (dγ t)).deriv
  rw [show deriv (fun x => f (γ x)) = fun t => fderiv ℝ f (γ t) (v t) from funext D]
  have DD := (((dF' (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (dγ 0)).clm_apply dv).deriv
  convert DD using 1 <;> first | rfl | (simp [γ,v,Function.comp_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,pow_two]; ring)

end OMA.P_mo_490040

open OMA.S_mo_490040 OMA.P_mo_490040 Complex
open scoped Matrix.Norms.Elementwise ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_490040.main := by
  intro n U v hv f hf A radial
  unfold flatLap
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  let gap := v i-v j
  have hg : gap ≠ 0 := sub_ne_zero.mpr (hv.ne (Finset.mem_Ioi.mp hj).ne)
  have term (z : ℂ) (hz : z*conj z=1) :
      angular f U.val A gap i j z = gap^2*hess f A (off U.val i j z) +
        2*gap*(radial j-radial i) := by
    unfold angular
    simp_rw [path_formula _ _ _ _ _ _ hz]
    rw [second f hf]
    simp [hess,radial,map_sub] <;> rfl
  change _ = 2*(radial i-radial j)/gap+(_+_)/(2*gap^2)
  rw [term 1 (by simp),term I (by simp)]
  field_simp [hg]
  ring

