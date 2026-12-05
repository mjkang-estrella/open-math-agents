import OMAStatements.S_mo_455109

namespace OMA.X_mo_455109
open OMA.S_mo_455109 MeasureTheory ProbabilityTheory

theorem c2 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (∀ z, HasDerivAt f (deriv f z) z) ∧ (∀ z, HasDerivAt (deriv f) (deriv (deriv f) z) z) := by
  have hf' : ContDiff ℝ (1 + 1) f := hf
  have h := contDiff_succ_iff_deriv.mp hf'
  exact ⟨fun z => (h.1 z).hasDerivAt,
    fun z => ((h.2.2.differentiable (by norm_num)) z).hasDerivAt⟩

theorem claimA (B v R Q : ℝ → ℝ) (hB : ∀ z, HasDerivAt B (deriv B z) z)
    (hv1 : ∀ z, HasDerivAt v (deriv v z) z) (hv2 : ∀ z, HasDerivAt (deriv v) (deriv (deriv v) z) z)
    (hR1 : ∀ z, HasDerivAt R (deriv R z) z) (hR2 : ∀ z, HasDerivAt (deriv R) (deriv (deriv R) z) z)
    (hQ1 : ∀ z, HasDerivAt Q (deriv Q z) z) (hQ2 : ∀ z, HasDerivAt (deriv Q) (deriv (deriv Q) z) z)
    (hQ : ∀ z, Q z ≠ 0) (x : ℝ) :
    forward (fun z => B z + v z * deriv Q z / Q z) v (fun z => R z * Q z) x =
      forward B v R x * Q x - R x * generator B v Q x := by
  have e1 : (fun z => (B z + v z * deriv Q z / Q z) * (R z * Q z)) =
      fun z => B z * (R z * Q z) + v z * (R z * deriv Q z) := by
    funext z; field_simp [hQ z]; try ring
  have e2 : deriv (fun z => v z * (R z * Q z)) =
      fun z => deriv v z * (R z * Q z) + v z * (deriv R z * Q z + R z * deriv Q z) :=
    funext fun z => ((hv1 z).mul ((hR1 z).mul (hQ1 z))).deriv
  have e3 : deriv (fun z => v z * R z) = fun z => deriv v z * R z + v z * deriv R z :=
    funext fun z => ((hv1 z).mul (hR1 z)).deriv
  have dB : Differentiable ℝ B := fun z => (hB z).differentiableAt
  have dv : Differentiable ℝ v := fun z => (hv1 z).differentiableAt
  have dv' : Differentiable ℝ (deriv v) := fun z => (hv2 z).differentiableAt
  have dR : Differentiable ℝ R := fun z => (hR1 z).differentiableAt
  have dR' : Differentiable ℝ (deriv R) := fun z => (hR2 z).differentiableAt
  have dQ : Differentiable ℝ Q := fun z => (hQ1 z).differentiableAt
  have dQ' : Differentiable ℝ (deriv Q) := fun z => (hQ2 z).differentiableAt
  simp only [forward, generator]
  rw [e1, e2, e3]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv.fun_neg]
  ring

theorem claimB (B v R Q : ℝ → ℝ) (hB : ∀ z, HasDerivAt B (deriv B z) z)
    (hv1 : ∀ z, HasDerivAt v (deriv v z) z) (hv2 : ∀ z, HasDerivAt (deriv v) (deriv (deriv v) z) z)
    (hR1 : ∀ z, HasDerivAt R (deriv R z) z) (hR2 : ∀ z, HasDerivAt (deriv R) (deriv (deriv R) z) z)
    (hQ1 : ∀ z, HasDerivAt Q (deriv Q z) z) (hQ2 : ∀ z, HasDerivAt (deriv Q) (deriv (deriv Q) z) z)
    (hR : ∀ z, R z ≠ 0) (x : ℝ) :
    -forward (fun z => -B z + deriv (fun w => v w * R w) z / R z) v (fun z => R z * Q z) x =
      forward B v R x * Q x - R x * generator B v Q x := by
  have e3 : deriv (fun z => v z * R z) = fun z => deriv v z * R z + v z * deriv R z :=
    funext fun z => ((hv1 z).mul (hR1 z)).deriv
  have e1 : (fun z => (-B z + deriv (fun w => v w * R w) z / R z) * (R z * Q z)) =
      fun z => -(B z * (R z * Q z)) + (deriv v z * R z + v z * deriv R z) * Q z := by
    funext z; rw [e3]; field_simp [hR z]; try ring
  have e2 : deriv (fun z => v z * (R z * Q z)) =
      fun z => deriv v z * (R z * Q z) + v z * (deriv R z * Q z + R z * deriv Q z) :=
    funext fun z => ((hv1 z).mul ((hR1 z).mul (hQ1 z))).deriv
  have dB : Differentiable ℝ B := fun z => (hB z).differentiableAt
  have dv : Differentiable ℝ v := fun z => (hv1 z).differentiableAt
  have dv' : Differentiable ℝ (deriv v) := fun z => (hv2 z).differentiableAt
  have dR : Differentiable ℝ R := fun z => (hR1 z).differentiableAt
  have dR' : Differentiable ℝ (deriv R) := fun z => (hR2 z).differentiableAt
  have dQ : Differentiable ℝ Q := fun z => (hQ1 z).differentiableAt
  have dQ' : Differentiable ℝ (deriv Q) := fun z => (hQ2 z).differentiableAt
  simp only [forward, generator]
  rw [e1, e2, e3]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv.fun_neg]
  ring

theorem fwd_const (b v g : ℝ → ℝ) (c y : ℝ) :
    forward b v (fun w => c * g w) y = c * forward b v g y := by
  simp only [forward]
  have e1 : (fun z => b z * (c * g z)) = fun z => c * (b z * g z) := by funext z; ring
  have e2 : (fun z => v z * (c * g z)) = fun z => c * (v z * g z) := by funext z; ring
  rw [e1, e2, deriv_const_mul_field', deriv_const_mul_field', deriv_const_mul_field']
  ring

end OMA.X_mo_455109

open OMA.X_mo_455109 OMA.S_mo_455109 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_455109.main := by
  intro b a r p h δ t hδ ht hr hp hmk μ _ K _ hm hK
  have hu : t + δ > t := by linarith
  refine ⟨?_, fun x y => ?_⟩
  · have hmr : Measurable (fun x => ENNReal.ofReal (r t x)) :=
      ENNReal.measurable_ofReal.comp (h.marginal_smooth t ht).continuous.measurable
    have hmp : Measurable (Function.uncurry fun x y => ENNReal.ofReal (p (t, t + δ) x y)) :=
      ENNReal.measurable_ofReal.comp hmk
    have hF : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (lagDensity r p δ t z.1 z.2)) := by
      have : Measurable (fun z : ℝ × ℝ => r t z.1 * Function.uncurry (p (t, t + δ)) z) :=
        ((h.marginal_smooth t ht).continuous.measurable.comp measurable_fst).mul hmk
      exact ENNReal.measurable_ofReal.comp this
    ext s hs
    have hKm : Measurable fun a => K a (Prod.mk a ⁻¹' s) := Kernel.measurable_kernel_prodMk_left hs
    rw [Measure.compProd_apply hs, hm, lintegral_withDensity_eq_lintegral_mul _ hmr hKm,
      withDensity_apply _ hs, ← lintegral_indicator hs, Measure.volume_eq_prod,
      lintegral_prod _ (hF.indicator hs).aemeasurable]
    apply lintegral_congr
    intro x
    have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    have hpx : Measurable (fun y => ENNReal.ofReal (p (t, t + δ) x y)) :=
      hmp.comp measurable_prodMk_left
    rw [Pi.mul_apply, hK x, withDensity_apply _ hsx, ← lintegral_indicator hsx,
      ← lintegral_const_mul _ (hpx.indicator hsx)]
    apply lintegral_congr
    intro y
    by_cases hxy : (x, y) ∈ s
    · have hxy' : y ∈ Prod.mk x ⁻¹' s := hxy
      rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxy', lagDensity, ENNReal.ofReal_mul (hr x).le]
    · have hxy' : y ∉ Prod.mk x ⁻¹' s := hxy
      rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hxy', mul_zero]
  · obtain ⟨hB, -⟩ := c2 _ (h.drift_smooth t ht)
    obtain ⟨hv1, hv2⟩ := c2 _ (h.variance_smooth t ht)
    obtain ⟨hR1, hR2⟩ := c2 _ (h.marginal_smooth t ht)
    obtain ⟨hQ1, hQ2⟩ := c2 _ (h.kernel_smooth t ht (t + δ) hu y)
    have hdiff := (h.time_regular t ht (t + δ) hu x y).hasFDerivAt
    set L := fderiv ℝ (fun z => p z x y) (t, t + δ) with hL
    have g1 : HasDerivAt (fun s => p (s, s + δ) x y) (L ((1 : ℝ), (1 : ℝ))) t := by
      have hc : HasDerivAt (fun s : ℝ => (s, s + δ)) ((1 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const δ)
      exact hdiff.comp_hasDerivAt t hc
    have g2 : HasDerivAt (fun s => p (s, t + δ) x y) (L ((1 : ℝ), (0 : ℝ))) t := by
      have hc : HasDerivAt (fun s : ℝ => (s, t + δ)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_const t (t + δ))
      exact hdiff.comp_hasDerivAt t hc
    have g3 : HasDerivAt (fun s => p (t, s) x y) (L ((0 : ℝ), (1 : ℝ))) (t + δ) := by
      have hc : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (t + δ) :=
        (hasDerivAt_const (t + δ) t).prodMk (hasDerivAt_id' (t + δ))
      exact hdiff.comp_hasDerivAt (t + δ) hc
    have kb := h.kernel_backward t ht (t + δ) hu x y
    have kf := h.kernel_forward t ht (t + δ) hu x y
    rw [g2.deriv] at kb
    rw [g3.deriv] at kf
    have hsplit : L ((1 : ℝ), (1 : ℝ)) = L ((1 : ℝ), (0 : ℝ)) + L ((0 : ℝ), (1 : ℝ)) := by
      rw [← map_add]; congr 1; simp
    have hT : HasDerivAt (fun s => lagDensity r p δ s x y)
        (forward (b t) (variance a t) (r t) x * p (t, t + δ) x y + r t x * L ((1 : ℝ), (1 : ℝ))) t :=
      (h.marginal_forward t ht x).mul g1
    have hfc : forward (b (t + δ)) (variance a (t + δ)) (lagDensity r p δ t x) y =
        r t x * forward (b (t + δ)) (variance a (t + δ)) (fun z => p (t, t + δ) x z) y :=
      fwd_const _ _ (fun z => p (t, t + δ) x z) (r t x) y
    have hA : forward (bridgeDrift b a p δ t y) (variance a t) (fun z => lagDensity r p δ t z y) x =
        forward (b t) (variance a t) (r t) x * p (t, t + δ) x y -
          r t x * generator (b t) (variance a t) (fun z => p (t, t + δ) z y) x :=
      claimA (b t) (variance a t) (r t) (fun z => p (t, t + δ) z y) hB hv1 hv2 hR1 hR2 hQ1 hQ2
        (fun z => (hp z y).ne') x
    have hBr : -forward (reverseDrift b a r t) (variance a t) (fun z => lagDensity r p δ t z y) x =
        forward (b t) (variance a t) (r t) x * p (t, t + δ) x y -
          r t x * generator (b t) (variance a t) (fun z => p (t, t + δ) z y) x :=
      claimB (b t) (variance a t) (r t) (fun z => p (t, t + δ) z y) hB hv1 hv2 hR1 hR2 hQ1 hQ2
        (fun z => (hr z).ne') x
    refine ⟨?_, ?_⟩
    · convert hT using 1
      rw [hA, hfc, hsplit, kb, kf]; ring
    · convert hT using 1
      rw [hBr, hfc, hsplit, kb, kf]; ring
