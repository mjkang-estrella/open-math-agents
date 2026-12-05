import OMAStatements.S_mo_142375

open OMA.S_mo_142375
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_142375.main := by
  intro H _ _ _ A hsym ⟨c, hc, hco⟩
  let K := A.kerᗮ
  have hAK (v : H) : A v ∈ K := by
    intro w hw
    have he : A w = 0 := hw
    rw [← hsym, he, inner_zero_left]
  let T : K →L[ℝ] K := (A.comp K.subtypeL).codRestrict K (fun u => hAK u)
  let F : K →L[ℝ] K →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hF : IsCoercive F := by
    refine ⟨c, hc, ?_⟩
    intro v
    change c * ‖(v : H)‖ * ‖(v : H)‖ ≤ ⟪A v, (v : H)⟫
    simpa only [pow_two, mul_assoc] using hco v v.property
  let E := hF.continuousLinearEquivOfBilin
  have hET (u : K) : E u = T u :=
    (hF.unique_continuousLinearEquivOfBilin (v := u) (f := T u) (fun _ => rfl)).symm
  let P := K.orthogonalProjectionOnto
  let B : H →L[ℝ] H := K.subtypeL.comp (E.symm.toContinuousLinearMap.comp P)
  have hBK (f : H) : B f ∈ K := (E.symm (P f)).property
  have hAB (f : H) : A (B f) = K.starProjection f := by
    have h := congrArg (fun u : K => (u : H)) (hET (E.symm (P f)))
    rw [E.apply_symm_apply] at h
    exact h.symm
  have hres (f : H) : f - A (B f) ∈ Kᗮ := by
    rw [hAB]
    exact K.sub_starProjection_mem_orthogonal f
  have hPinv : IsPinv A B :=
    fun f => ⟨hBK f, fun v => Submodule.inner_right_of_mem_orthogonal (hAK v) (hres f)⟩
  have hpair (f : H) : ⟪B f, f⟫ = ⟪A (B f), B f⟫ := by
    have h := Submodule.inner_right_of_mem_orthogonal (hBK f) (hres f)
    rw [inner_sub_right, sub_eq_zero] at h
    exact h.trans (real_inner_comm _ _)
  refine ⟨B, hPinv, ?_, ?_, ?_⟩
  · intro B' hB'
    funext f
    let u : K := ⟨B' f, (hB' f).1⟩
    let v : K := ⟨B f, hBK f⟩
    have hr : f - A (B' f) ∈ Kᗮ := by
      intro w hw
      let z := E.symm (⟨w, hw⟩ : K)
      have he : A (z : H) = w := by
        have et := congrArg (fun q : K => (q : H)) (hET z)
        change ((E (E.symm ⟨w, hw⟩) : K) : H) = A (z : H) at et
        rw [E.apply_symm_apply] at et
        exact et.symm
      rw [← he]
      exact (hB' f).2 z
    have hAB' : A (B' f) = K.starProjection f :=
      (Submodule.eq_starProjection_of_mem_orthogonal (hAK _) hr).symm
    have huv : E u = E v := by
      rw [hET, hET]
      apply Subtype.ext
      exact hAB'.trans (hAB f).symm
    exact congrArg (fun q : K => (q : H)) (E.injective huv)
  · intro f
    rw [hpair]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hco _ (hBK f))
  · let d := ‖A‖ + 1
    have hd : 0 < d := by dsimp [d]; positivity
    refine ⟨c / d ^ 2, by positivity, ?_⟩
    intro f hf
    have hfK : f ∈ K := by
      obtain ⟨v, rfl⟩ := hf
      exact hAK v
    have hAf : A (B f) = f := (hAB f).trans (K.starProjection_eq_self_iff.mpr hfK)
    have hnorm : ‖f‖ ≤ d * ‖B f‖ := by
      calc
        ‖f‖ = ‖A (B f)‖ := congrArg norm hAf.symm
        _ ≤ ‖A‖ * ‖B f‖ := A.le_opNorm (B f)
        _ ≤ d * ‖B f‖ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    have hsq : ‖f‖ ^ 2 ≤ d ^ 2 * ‖B f‖ ^ 2 := by
      rw [← mul_pow]
      gcongr
    calc
      c / d ^ 2 * ‖f‖ ^ 2 = (c * ‖f‖ ^ 2) / d ^ 2 := by ring
      _ ≤ c * ‖B f‖ ^ 2 := (div_le_iff₀ (by positivity)).2 (by
        nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le])
      _ ≤ ⟪B f, f⟫ := (hco _ (hBK f)).trans_eq (hpair f).symm
