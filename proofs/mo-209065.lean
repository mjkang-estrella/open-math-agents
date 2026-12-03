import OMAStatements.S_mo_209065

namespace OMA.S_mo_209065.Endpoint

open Filter Set
open scoped Topology

variable {V : ℝ → ℝ} {c : ℝ} (S : Shooting V c)

private theorem uc {X : Type*} [TopologicalSpace X] {x e : X → ℝ}
    (hx : Continuous x) (he : Continuous e) : Continuous (fun t => S.u (x t) (e t)) :=
  S.cu.comp (hx.prodMk he)

private theorem vc {X : Type*} [TopologicalSpace X] {x e : X → ℝ}
    (hx : Continuous x) (he : Continuous e) : Continuous (fun t => S.v (x t) (e t)) :=
  S.cv.comp (hx.prodMk he)

private noncomputable def J (x a b : ℝ) := ∫ t in c..x, S.u t a * S.u t b

private theorem jc {X : Type*} [TopologicalSpace X] {x a b : X → ℝ}
    (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => J S (x t) (a t) (b t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t r => S.u r (a t) * S.u r (b t))
    ((uc S continuous_snd (ha.comp continuous_fst)).mul
      (uc S continuous_snd (hb.comp continuous_fst))) hx

private theorem green (x a b : ℝ) :
    S.u x a * S.v x b - S.v x a * S.u x b = (a-b) * J S x a b := by
  have h (t : ℝ) : HasDerivAt
      (fun y => S.u y a * S.v y b - S.v y a * S.u y b)
      ((a-b) * (S.u t a * S.u t b)) t := by
    convert (((S.ode t a).1.mul (S.ode t b).2).sub
      ((S.ode t a).2.mul (S.ode t b).1)) using 1 <;> first | rfl | ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := x)
    (fun t _ => h t) ((continuous_const.mul ((uc S continuous_id continuous_const).mul
      (uc S continuous_id continuous_const))).intervalIntegrable _ _)
  simpa [J, intervalIntegral.integral_const_mul, (S.initial a).1, (S.initial b).1] using hh.symm

private theorem norm_ne {z : ℝ} (hz : z ≠ c) (e : ℝ) : J S z e e ≠ 0 := by
  have huv : UniqueDiffOn ℝ (uIcc c z) := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [uIcc_comm, uIcc_of_le h.le]
      exact uniqueDiffOn_Icc h
    · rw [uIcc_of_le h.le]
      exact uniqueDiffOn_Icc h
  have hex : ∃ x ∈ uIcc c z, S.u x e ≠ 0 := by
    by_contra! h
    have hzero : HasDerivWithinAt (fun x => S.u x e) 0 (uIcc c z) c :=
      ((hasDerivAt_const c (0 : ℝ)).hasDerivWithinAt).congr h (S.initial e).1
    have hh := hzero.derivWithin (huv c left_mem_uIcc)
    rw [((S.ode c e).1.hasDerivWithinAt.derivWithin (huv c left_mem_uIcc)), (S.initial e).2] at hh
    norm_num at hh
  have pos (a b : ℝ) (hab : a < b) (h : ∃ x ∈ Icc a b, S.u x e ≠ 0) :
      0 < ∫ t in a..b, S.u t e * S.u t e := by
    apply intervalIntegral.integral_pos hab
      (((uc S continuous_id continuous_const).mul (uc S continuous_id continuous_const)).continuousOn)
      (fun x _ => mul_self_nonneg _)
    obtain ⟨x,hx,hne⟩ := h
    exact ⟨x,hx,mul_self_pos.mpr hne⟩
  unfold J
  rcases lt_or_gt_of_ne hz with h | h
  · rw [intervalIntegral.integral_symm]
    exact neg_ne_zero.mpr (pos z c h (by simpa [uIcc_comm c z,uIcc_of_le h.le] using hex)).ne'
  · exact (pos c z h (by simpa [uIcc_of_le h.le] using hex)).ne'

private noncomputable def R (x a : ℝ) := S.u x a / S.v x a
private noncomputable def A (x a : ℝ) :=
  (S.v x a * S.v x a - S.u x a * ((V x-a)*S.u x a)) / S.v x a ^ 2
private noncomputable def B (x a : ℝ) := J S x a a / (S.v x a * S.v x a)

private theorem energy {x a : ℝ} (hv : S.v x a ≠ 0) :
    HasDerivAt (R S x) (B S x a) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hj := jc S (continuous_const (y := x)) continuous_id (continuous_const (y := a))
  have hv' := vc S (continuous_const (y := x)) (continuous_id (X := ℝ))
  have ht := hj.continuousAt.div (hv'.continuousAt.mul continuousAt_const) (mul_ne_zero hv hv)
  apply (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, (hv'.continuousAt.eventually_ne hv).filter_mono
    (nhdsWithin_le_nhds (s := {a}ᶜ))] with r hr hvr
  have hn : r-a ≠ 0 := sub_ne_zero.mpr hr
  rw [slope_fun_def_field]
  dsimp [R]
  change S.v x r ≠ 0 at hvr
  rw [div_sub_div _ _ hvr hv, green S x r a]
  field_simp

private abbrev scale (a : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ a

private theorem branch (hV : Continuous V) (z e : ℝ) (hz : z ≠ c) (hroot : S.u z e = 0) :
    ∃ E : ℝ → ℝ, E z = e ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (z, e), S.u p.1 p.2 = 0 ↔ E p.1 = p.2) ∧
      HasDerivAt E (-(S.v z e ^ 2) / (∫ t in c..z, S.u t e ^ 2)) z := by
  have hn := norm_ne S hz e
  have hv : S.v z e ≠ 0 := by
    intro h
    have hj := (jc S (continuous_const (y := z)) continuous_id (continuous_const (y := e))).continuousAt.eventually_ne hn
    obtain ⟨r, hr, hJ⟩ := ((show ∀ᶠ r in 𝓝[≠] e, r ≠ e from self_mem_nhdsWithin).and
      (hj.filter_mono nhdsWithin_le_nhds)).exists
    have hh := green S z r e
    rw [h,hroot,mul_zero,mul_zero,sub_self] at hh
    exact (mul_ne_zero (sub_ne_zero.mpr hr) hJ) hh.symm
  have hvN : ∀ᶠ p : ℝ × ℝ in 𝓝 (z,e), S.v p.1 p.2 ≠ 0 := S.cv.continuousAt.eventually_ne (x := (z,e)) hv
  let f₁ := fun x a => scale (A S x a)
  let f₂ := fun x a => scale (B S x a)
  have d₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (z,e), HasFDerivAt (R S · p.2) (f₁ p.1 p.2) p.1 := by
    filter_upwards [hvN] with p hp
    exact (((S.ode p.1 p.2).1.div (S.ode p.1 p.2).2 hp)).hasFDerivAt
  have d₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (z,e), HasFDerivAt (R S p.1 ·) (f₂ p.1 p.2) p.2 := by
    filter_upwards [hvN] with p hp
    exact (energy S hp).hasFDerivAt
  have cv := S.cv.continuousAt (x := (z,e))
  have cu := S.cu.continuousAt (x := (z,e))
  have cA : ContinuousAt (Function.uncurry (A S)) (z,e) :=
    ((cv.mul cv).sub (cu.mul (((hV.comp continuous_fst).continuousAt.sub continuous_snd.continuousAt).mul cu))).div
      (cv.pow 2) (pow_ne_zero _ hv)
  have cB : ContinuousAt (Function.uncurry (B S)) (z,e) :=
    (jc S continuous_fst continuous_snd continuous_snd).continuousAt.div (cv.mul cv) (mul_ne_zero hv hv)
  have cs : Continuous (scale : ℝ → ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE.continuous
  have c₁ : ContinuousAt (Function.uncurry f₁) (z,e) := cs.continuousAt.comp cA
  have c₂ : ContinuousAt (Function.uncurry f₂) (z,e) := cs.continuousAt.comp cB
  have hB : B S z e ≠ 0 := div_ne_zero hn (mul_ne_zero hv hv)
  have hi : f₂ z e ∘L scale (B S z e)⁻¹ = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    change t * (B S z e)⁻¹ * B S z e = t
    field_simp
  have hi' : scale (B S z e)⁻¹ ∘L f₂ z e = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    change t * B S z e * (B S z e)⁻¹ = t
    field_simp
  have inv := ContinuousLinearMap.IsInvertible.of_inverse hi hi'
  let E := implicitFunctionOfBivariate d₁ d₂ c₁ c₂ inv
  have graph := eventually_apply_eq_iff_implicitFunctionOfBivariate d₁ d₂ c₁ c₂ inv
  have gz : ∀ᶠ p : ℝ × ℝ in 𝓝 (z,e), S.u p.1 p.2 = 0 ↔ E p.1 = p.2 := by
    filter_upwards [graph,hvN] with p hp hpv
    simpa [R,hroot,div_eq_zero_iff,hpv,E] using hp
  refine ⟨E,gz.self_of_nhds.mp hroot,gz,?_⟩
  have hd := (hasStrictFDerivAt_implicitFunctionOfBivariate d₁ d₂ c₁ c₂ inv).hasFDerivAt.hasDerivAt
  change HasDerivAt E _ z at hd
  convert hd using 1
  change _ = ((-(f₂ z e).inverse) ((f₁ z e) 1))
  rw [ContinuousLinearMap.inverse_eq hi hi']
  change _ = -(1 * A S z e * (B S z e)⁻¹)
  simp only [A, B, hroot,zero_mul,sub_zero,one_mul,J,← sq]
  field_simp

end OMA.S_mo_209065.Endpoint

theorem OMA.solution : type_of% @OMA.S_mo_209065.main := by
  intro V hV c S z e hz he
  exact OMA.S_mo_209065.Endpoint.branch S hV z e hz he
