import OMAStatements.S_mo_227791

open Set Filter MeasureTheory Asymptotics
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_227791

-- Trivialize at the constant-control trajectory and estimate the quadratic remainder.
set_option maxHeartbeats 3000000 in
private theorem matrixEndpointDerivative
    {n : ℕ} [Nonempty (Fin n)] {T : ℝ} (hT : 0 < T) {A B : M n}
    (hA : IsSu A) (hB : IsSu B)
    (U : Controls T → ℝ → M n)
    (hzero : ∀ w, U w 0 = 1)
    (hu : ∀ w t, t ∈ Icc 0 T → U w t ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hode : ∀ w t (ht : t ∈ Icc 0 T),
      HasDerivWithinAt (U w) ((A + w ⟨t, ht⟩ • B) * U w t) (Icc 0 T) t)
    (c : ℝ) :
    ∃ L : Controls T →L[ℝ] M n,
      HasFDerivAt (fun w => star (U (ContinuousMap.const _ c) T) * U w T)
        L (ContinuousMap.const _ c) ∧
      ∀ v, L v = ∫ t in (0 : ℝ)..T,
        v (projIcc 0 T hT.le t) •
          (star (U (ContinuousMap.const _ c) t) * B * U (ContinuousMap.const _ c) t) := by
  let wc : Controls T := ContinuousMap.const _ c
  let V := U wc
  let e (v : Controls T) (t : ℝ) := v (projIcc 0 T hT.le t)
  let Z (v : Controls T) (t : ℝ) := star (V t) * U (wc + v) t
  let K (t : ℝ) := star (V t) * B * V t
  let R (v : Controls T) (t : ℝ) := e v t • (star (V t) * B * U (wc + v) t)
  let Q (v : Controls T) (t : ℝ) := e v t • K t
  have unitaryU (w : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      U w t ∈ unitary (M n) :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (hu w t ht)).1
  have bothU (w : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      star (U w t) * U w t = 1 ∧ U w t * star (U w t) = 1 :=
    Unitary.mem_iff.mp (unitaryU w t ht)
  have hnorm (w : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖U w t‖ = 1 :=
    CStarRing.norm_coe_unitary (⟨U w t, unitaryU w t ht⟩ : unitary (M n))
  have hUcont (w : Controls T) : ContinuousOn (U w) (Icc 0 T) :=
    fun t ht => (hode w t ht).continuousWithinAt
  have hecont (v : Controls T) : Continuous (e v) :=
    v.continuous.comp continuous_projIcc
  have he_le (v : Controls T) (t : ℝ) : ‖e v t‖ ≤ ‖v‖ := v.norm_coe_le_norm _
  have hKcont : ContinuousOn K (Icc 0 T) :=
    (((hUcont wc).star).mul continuousOn_const).mul (hUcont wc)
  have hRcont (v : Controls T) : ContinuousOn (R v) (Icc 0 T) :=
    (hecont v).continuousOn.smul
      ((((hUcont wc).star).mul continuousOn_const).mul (hUcont (wc + v)))
  have hQcont (v : Controls T) : ContinuousOn (Q v) (Icc 0 T) :=
    (hecont v).continuousOn.smul hKcont
  have hRi (v : Controls T) : IntervalIntegrable (R v) volume 0 T := by
    exact (uIcc_of_le hT.le ▸ hRcont v : ContinuousOn (R v) (uIcc 0 T)).intervalIntegrable
  have hQi (v : Controls T) : IntervalIntegrable (Q v) volume 0 T := by
    exact (uIcc_of_le hT.le ▸ hQcont v : ContinuousOn (Q v) (uIcc 0 T)).intervalIntegrable
  have hCstar : star (A + c • B) = -(A + c • B) := by
    have hcstar : star c = c := star_trivial c
    rw [star_add, star_smul, hcstar, hA.1, hB.1, smul_neg, neg_add]
  have hZderiv (v : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (Z v) (R v t) (Icc 0 T) t := by
    have hV : HasDerivWithinAt V ((A + c • B) * V t) (Icc 0 T) t :=
      hode wc t ht
    have hpert :
        HasDerivWithinAt (U (wc + v)) ((A + (c + e v t) • B) * U (wc + v) t)
          (Icc 0 T) t := by
      simpa [wc, e, projIcc_of_mem hT.le ht] using hode (wc + v) t ht
    have h := hV.star.mul hpert
    change HasDerivWithinAt (Z v) _ (Icc 0 T) t at h
    convert h using 1
    rw [star_mul, hCstar]
    simp only [R, add_smul, ← add_assoc, add_mul, mul_add, mul_neg,
      neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  have hZzero (v : Controls T) : Z v 0 = 1 := by simp [Z, V, hzero]
  have hMbound (w : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖star (V t) * B * U w t‖ ≤ ‖B‖ := by
    calc
      _ ≤ (‖star (V t)‖ * ‖B‖) * ‖U w t‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖B‖ := by simp [V, hnorm _ _ ht]
  have hRbound (v : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖R v t‖ ≤ ‖v‖ * ‖B‖ := by
    exact (norm_smul _ _).le.trans
      (mul_le_mul (he_le v t) (hMbound (wc + v) t ht) (norm_nonneg _) (norm_nonneg _))
  have hZbound (v : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖Z v t - 1‖ ≤ ‖v‖ * ‖B‖ * T := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (hZderiv v)
      (fun x hx => hRbound v x ⟨hx.1, hx.2.le⟩) t ht
    rw [hZzero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hKbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖K t‖ ≤ ‖B‖ := hMbound wc t ht
  have hQbound (v : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖Q v t‖ ≤ ‖v‖ * ‖B‖ := by
    exact (norm_smul _ _).le.trans
      (mul_le_mul (he_le v t) (hKbound t ht) (norm_nonneg _) (norm_nonneg _))
  let l : Controls T →ₗ[ℝ] M n :=
    { toFun := fun v => ∫ t in (0 : ℝ)..T, Q v t
      map_add' := fun v w => by
        rw [← intervalIntegral.integral_add (hQi v) (hQi w)]
        apply intervalIntegral.integral_congr
        intro t ht
        simp [Q, e, add_smul]
      map_smul' := fun r v => by
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro t ht
        simp [Q, e, smul_smul] }
  let L := l.mkContinuous (‖B‖ * T) fun v => by
    change ‖∫ t in (0 : ℝ)..T, Q v t‖ ≤ (‖B‖ * T) * ‖v‖
    calc
      _ ≤ (‖v‖ * ‖B‖) * |T - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t ht => hQbound v t (by simpa only [uIcc_of_le hT.le] using uIoc_subset_uIcc ht))
      _ = _ := by rw [sub_zero, abs_of_pos hT]; ring
  refine ⟨L, ?_, fun v => rfl⟩
  have hZi (v : Controls T) : Z v T - 1 = ∫ t in (0 : ℝ)..T, R v t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le
      (fun t ht => (hZderiv v t ht).continuousWithinAt) ?_ (hRi v), hZzero]
    exact fun t ht => ((hZderiv v t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have hdiff (v : Controls T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      R v t - Q v t = e v t • (K t * (Z v t - 1)) := by
    have hmul : K t * Z v t = star (V t) * B * U (wc + v) t := by
      calc
        K t * Z v t = star (V t) * B * (V t * star (V t)) * U (wc + v) t := by
          simp only [K, Z, mul_assoc]
        _ = _ := by rw [(bothU wc t ht).2, mul_one]
    rw [mul_sub, mul_one, hmul, smul_sub]
  have herror (v : Controls T) :
      ‖Z v T - 1 - L v‖ ≤ (‖B‖ * T)^2 * ‖v‖^2 := by
    change ‖Z v T - 1 - ∫ t in (0 : ℝ)..T, Q v t‖ ≤ _
    rw [hZi, ← intervalIntegral.integral_sub (hRi v) (hQi v)]
    calc
      _ ≤ (‖v‖ * (‖B‖ * (‖v‖ * ‖B‖ * T))) * |T - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        have ht' : t ∈ Icc 0 T := by
          simpa only [uIcc_of_le hT.le] using uIoc_subset_uIcc ht
        rw [hdiff v t ht', norm_smul]
        gcongr
        · exact he_le v t
        · exact (norm_mul_le _ _).trans
            (mul_le_mul (hKbound t ht') (hZbound v t ht') (norm_nonneg _) (norm_nonneg _))
      _ = _ := by rw [sub_zero, abs_of_pos hT]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsmall : ∀ᶠ v : Controls T in nhds 0, (‖B‖ * T)^2 * ‖v‖ < ε :=
    (((continuous_const.mul continuous_norm).continuousAt :
      ContinuousAt (fun v : Controls T => (‖B‖ * T)^2 * ‖v‖) 0).tendsto).eventually
        (eventually_lt_nhds (by simpa using hε))
  filter_upwards [hsmall] with v hv
  have hVT : star (V T) * V T = 1 := (bothU wc T ⟨hT.le, le_rfl⟩).1
  change ‖Z v T - star (V T) * V T - L v‖ ≤ ε * ‖v‖
  rw [hVT]
  refine (herror v).trans ?_
  rw [pow_two ‖v‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)

private theorem isSu_smul_add {n : ℕ} {D E : M n} (hD : IsSu D) (hE : IsSu E)
    (a b : ℝ) : IsSu (a • D + b • E) := by
  constructor
  · have ha : star a = a := star_trivial a
    have hb : star b = b := star_trivial b
    simp only [star_add, star_smul, ha, hb, hD.1, hE.1, smul_neg, neg_add]
  · simp only [Matrix.trace_add, Matrix.trace_smul, hD.2, hE.2, smul_zero, add_zero]

-- Two traceless imaginary diagonal directions give a nonzero kernel of the real trace pairing.
private theorem diagonalTraceObstruction {n : ℕ} (hn : 3 ≤ n)
    (C B : M n) (hC : star C = -C) :
    ∃ D : M n, IsSu D ∧ D ≠ 0 ∧ Commute C D ∧ (Matrix.trace (D * B)).re = 0 := by
  classical
  let H : M n := Complex.I • C
  have hH : H.IsHermitian := by
    change star H = H
    simp [H, star_smul, hC]
  let F := Unitary.conjStarAlgAut ℂ (M n) hH.eigenvectorUnitary
  let diag : M n := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hHdiag : H = F diag := hH.spectral_theorem
  have hCdiag : C = F ((-Complex.I) • diag) := by
    rw [map_smul, ← hHdiag]
    simp [H, smul_smul, Complex.I_mul_I]
  have htrace (X : M n) : Matrix.trace (F X) = Matrix.trace X := by
    change Matrix.trace ((Unitary.conjStarAlgAut ℂ (M n) hH.eigenvectorUnitary) X) = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
  have hdiag_comm (d : Fin n → ℂ) : Commute C (F (Matrix.diagonal d)) := by
    have h : Commute diag (Matrix.diagonal d) := by
      change diag * Matrix.diagonal d = Matrix.diagonal d * diag
      simp only [diag, Matrix.diagonal_mul_diagonal, mul_comm]
    rw [hCdiag]
    exact (h.smul_left (-Complex.I)).map F
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [i, k] at this
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [j, k] at this
  let d (a b : Fin n) : Fin n → ℂ := Pi.single a Complex.I - Pi.single b Complex.I
  let X (a b : Fin n) := F (Matrix.diagonal (d a b))
  have hXsu (a b : Fin n) : IsSu (X a b) := by
    constructor
    · have hd : star (Matrix.diagonal (d a b)) = -Matrix.diagonal (d a b) := by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        have hd' : star (d a b) = -(d a b) := by
          funext t
          simp only [d, Pi.sub_apply, Pi.neg_apply, Pi.star_apply, star_sub, Pi.single_apply]
          split <;> split <;> simp
        rw [hd']
        exact (Matrix.diagonal_neg (d a b)).symm
      change star (F _) = -(F _)
      rw [← map_star, hd, map_neg]
    · rw [show X a b = F (Matrix.diagonal (d a b)) from rfl, htrace, Matrix.trace_diagonal]
      simp [d, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq']
  let x := (Matrix.trace (X i j * B)).re
  let y := (Matrix.trace (X j k * B)).re
  have hl (a b : ℝ) :
      (Matrix.trace ((a • X i j + b • X j k) * B)).re = a * x + b * y := by
    simp [x, y, add_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.mul_re]
  have hnonzero (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      a • X i j + b • X j k ≠ 0 := by
    intro h
    have h0 : a • Matrix.diagonal (d i j) + b • Matrix.diagonal (d j k) = 0 := by
      apply F.injective
      have hF (r : ℝ) (A : M n) : F (r • A) = r • F A := by
        exact map_smul (F.toAlgEquiv.restrictScalars ℝ) r A
      calc
        F (a • Matrix.diagonal (d i j) + b • Matrix.diagonal (d j k)) =
            F (a • Matrix.diagonal (d i j)) + F (b • Matrix.diagonal (d j k)) := map_add F _ _
        _ = a • X i j + b • X j k := by rw [hF, hF]
        _ = 0 := h
        _ = F 0 := (map_zero F).symm
    have ha := congrArg (fun A : M n => (A i i).im) h0
    have hb := congrArg (fun A : M n => (A k k).im) h0
    simp [d, hij, hik, Ne.symm hik, Ne.symm hjk,
      Complex.real_smul, Complex.mul_im] at ha hb
    tauto
  have hcomm (a b : ℝ) : Commute C (a • X i j + b • X j k) :=
    ((hdiag_comm (d i j)).smul_right a).add_right ((hdiag_comm (d j k)).smul_right b)
  by_cases hx : x = 0
  · refine ⟨1 • X i j + 0 • X j k, isSu_smul_add (hXsu i j) (hXsu j k) 1 0,
      hnonzero 1 0 (Or.inl one_ne_zero), hcomm 1 0, ?_⟩
    rw [hl, hx]
    ring
  · refine ⟨y • X i j + (-x) • X j k, isSu_smul_add (hXsu i j) (hXsu j k) y (-x),
      hnonzero y (-x) (Or.inr (neg_ne_zero.mpr hx)), hcomm y (-x), ?_⟩
    rw [hl]
    ring

private theorem trace_square_re_ne_zero {n : ℕ} {D : M n}
    (hD : IsSu D) (hne : D ≠ 0) : (Matrix.trace (D * D)).re ≠ 0 := by
  have h : 0 < (Matrix.trace (star D * D)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    have hs (i j : Fin n) : 0 ≤ (D j i).re * (D j i).re + (D j i).im * (D j i).im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    obtain ⟨i, j, hij⟩ : ∃ i j, D j i ≠ 0 := by
      by_contra! hn
      exact hne (Matrix.ext fun i j => hn j i)
    have hp : 0 < (D j i).re * (D j i).re + (D j i).im * (D j i).im := by
      by_contra! hn
      apply hij
      apply Complex.ext <;> simp <;> nlinarith
    apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => hs a b))
    exact ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => hs i b)
      ⟨j, Finset.mem_univ _, hp⟩⟩
  rw [hD.1, neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  exact ne_of_lt (by linarith)

set_option maxHeartbeats 2000000 in
private theorem constantControlSingular
    {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T) {A B : M n}
    (hA : IsSu A) (hB : IsSu B)
    (U : Controls T → ℝ → M n)
    (hzero : ∀ w, U w 0 = 1)
    (hu : ∀ w t, t ∈ Icc 0 T → U w t ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hode : ∀ w t (ht : t ∈ Icc 0 T),
      HasDerivWithinAt (U w) ((A + w ⟨t, ht⟩ • B) * U w t) (Icc 0 T) t)
    (c : ℝ) :
    DifferentiableAt ℝ (fun w => U w T) (ContinuousMap.const _ c) ∧
    Singular (fun w => U w T) (ContinuousMap.const _ c) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L, hLderiv, hL⟩ := matrixEndpointDerivative hT hA hB U hzero hu hode c
  let wc : Controls T := ContinuousMap.const _ c
  let V := U wc
  let C := A + c • B
  have hcstar : star c = c := star_trivial c
  have hC : star C = -C := by
    simp only [C, star_add, star_smul, hcstar, hA.1, hB.1, smul_neg, neg_add]
  obtain ⟨D, hD, hDne, hcomm, hDB⟩ := diagonalTraceObstruction hn C B hC
  have huV (t : ℝ) (ht : t ∈ Icc 0 T) :
      star (V t) * V t = 1 ∧ V t * star (V t) = 1 :=
    Unitary.mem_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hu wc t ht)).1
  -- The constant flow preserves every matrix in the centralizer of its generator.
  have hDV (t : ℝ) (ht : t ∈ Icc 0 T) :
      star (V t) * D * V t = D := by
    let F (t : ℝ) := star (V t) * D * V t
    have hFderiv (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt F 0 (Icc 0 T) s := by
      have hV' : HasDerivWithinAt V (C * V s) (Icc 0 T) s := hode wc s hs
      have h := (hV'.star.mul_const D).mul hV'
      change HasDerivWithinAt F _ (Icc 0 T) s at h
      convert h using 1
      symm
      rw [star_mul, hC]
      calc
        _ = -(star (V s) * (C * D) * V s) + star (V s) * (D * C) * V s := by
          simp only [mul_neg, neg_mul, mul_assoc]
        _ = 0 := by rw [hcomm.eq, neg_add_cancel]
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hFderiv
      (C := 0) (by simp) t ht
    have hz : F t - F 0 = 0 := norm_le_zero_iff.mp (by simpa using h)
    simpa [F, V, hzero] using sub_eq_zero.mp hz
  have hVDC (t : ℝ) (ht : t ∈ Icc 0 T) : V t * D * star (V t) = D := by
    calc
      _ = V t * (star (V t) * D * V t) * star (V t) := by rw [hDV t ht]
      _ = (V t * star (V t)) * D * (V t * star (V t)) := by simp only [mul_assoc]
      _ = D := by rw [(huV t ht).2, one_mul, mul_one]
  let P : M n →L[ℝ] ℝ :=
    Complex.reCLM.comp ((Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.comp
      (ContinuousLinearMap.mul ℝ (M n) D))
  have hP (Y : M n) : P Y = (Matrix.trace (D * Y)).re := rfl
  have hPL (v : Controls T) : P (L v) = 0 := by
    let q (t : ℝ) := v (projIcc 0 T hT.le t) • (star (V t) * B * V t)
    have hcont : ContinuousOn V (Icc 0 T) := fun t ht => (hode wc t ht).continuousWithinAt
    have hqcont : ContinuousOn q (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact ((v.continuous.comp continuous_projIcc).continuousOn.smul
        ((hcont.star.mul continuousOn_const).mul hcont))
    have hlv := hL v
    change L v = ∫ t in (0 : ℝ)..T, q t at hlv
    rw [hlv, ← P.intervalIntegral_comp_comm hqcont.intervalIntegrable]
    calc
      _ = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using ht
        have htrace : Matrix.trace (D * (star (V t) * B * V t)) = Matrix.trace (D * B) := by
          calc
            _ = Matrix.trace ((D * star (V t) * B) * V t) := by simp only [mul_assoc]
            _ = Matrix.trace (V t * (D * star (V t) * B)) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((V t * D * star (V t)) * B) := by simp only [mul_assoc]
            _ = _ := by rw [hVDC t ht']
        change P (q t) = 0
        rw [show q t = v (projIcc 0 T hT.le t) • (star (V t) * B * V t) from rfl,
          map_smul, hP, htrace, hDB, smul_zero]
      _ = 0 := by simp
  have hVend := (huV T (right_mem_Icc.mpr hT.le)).2
  have hF : HasFDerivAt (fun w => U w T) (V T • L) wc := by
    have h := hLderiv.const_mul (V T)
    change HasFDerivAt (fun w => V T * (star (V T) * U w T)) (V T • L) wc at h
    simpa only [← mul_assoc, hVend, one_mul] using h
  refine ⟨hF.differentiableAt, D, hD, fun v hv => ?_⟩
  rw [hF.fderiv] at hv
  change V T * L v = V T * D at hv
  have hh := congrArg (fun a : M n => star (V T) * a) hv
  simp only [← mul_assoc, (huV T (right_mem_Icc.mpr hT.le)).1, one_mul] at hh
  exact trace_square_re_ne_zero hD hDne (by
    have hz := hPL v
    rw [hh, hP] at hz
    exact hz)

end OMA.S_mo_227791

open OMA.S_mo_227791 in
theorem OMA.solution : type_of% @OMA.S_mo_227791.main := by
  intro n hn T hT A B hA hB _ U hzero hu hode _ c
  have hsing := constantControlSingular hn hT hA hB U hzero hu hode
  refine ⟨(hsing c).1, (hsing c).2, fun ε hε => ?_⟩
  let c' := c + ε / 2
  let w : Controls T := ContinuousMap.const _ c'
  have hd : dist w (ContinuousMap.const _ c) = ε / 2 := by
    rw [dist_eq_norm]
    have hs : w - ContinuousMap.const _ c = ContinuousMap.const _ (ε / 2) := by
      ext t
      change c + ε / 2 - c = ε / 2
      ring
    rw [hs]
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      rw [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · have h := (ContinuousMap.const (Icc (0 : ℝ) T) (ε / 2)).norm_coe_le_norm
        ⟨0, left_mem_Icc.mpr hT.le⟩
      simpa only [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
        using h
  exact ⟨w, hd.symm ▸ by linarith, hd.symm ▸ by linarith, (hsing c').2⟩
