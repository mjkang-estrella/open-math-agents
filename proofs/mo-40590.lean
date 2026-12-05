import OMAStatements.S_mo_40590

open ContinuousLinearMap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40590.main) := by
  intro h
  let X := ℂ × ℂ
  let K : X →L[ℂ] X := ((2 : ℂ) • snd ℂ ℂ ℂ).prod 0
  have hK (x : X) : K x = (2 * x.2, 0) := by rfl
  have hc : IsCompactOperator K := by
    have hi : IsCompactOperator (_root_.id : X → X) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    exact hi.comp_clm K
  have hn : IsNilpotent K := by
    refine ⟨2, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    simp [pow_two, hK]
    rfl
  have hi : Function.Injective (ContinuousLinearMap.id ℂ X + K) := by
    intro x y hxy
    have h₁ := congrArg Prod.fst hxy
    have h₂ := congrArg Prod.snd hxy
    simp only [add_apply, id_apply, hK] at h₁ h₂
    change x.1 + 2 * x.2 = y.1 + 2 * y.2 at h₁
    change x.2 + 0 = y.2 + 0 at h₂
    simp only [add_zero] at h₂
    exact Prod.ext (add_right_cancel (h₂ ▸ h₁)) h₂
  have hs : spectrum ℂ K = {0} := by
    ext z
    rw [Set.mem_singleton_iff, spectrum.mem_iff]
    constructor
    · intro hz
      by_contra hnonzero
      refine hz ?_
      rw [sub_eq_add_neg]
      exact hn.neg.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr hnonzero).map _) 
        (Algebra.commute_algebraMap_left _ _).symm
    · rintro rfl
      simpa using (hn.neg.not_isUnit : ¬ IsUnit (-K))
  obtain ⟨L, hL, _, hnorm⟩ := h X K hc hi
  have hnorm' : ‖L‖ = 1 := by
    simpa [hs, Metric.infDist_singleton, dist_eq_norm] using hnorm
  let x : X := (-2, 1)
  have hval := DFunLike.congr_fun hL x
  have hx : (ContinuousLinearMap.id ℂ X + K) x = (0, 1) := by
    simp only [add_apply, id_apply, hK]
    apply Prod.ext
    · change (-2 : ℂ) + 2 * 1 = 0
      norm_num
    · change (1 : ℂ) + 0 = 1
      simp
  change L ((ContinuousLinearMap.id ℂ X + K) x) = x at hval
  rw [hx] at hval
  have hbound := L.le_opNorm (0, 1)
  rw [hval, hnorm'] at hbound
  have hfst : (2 : ℝ) ≤ ‖x‖ := by
    change (2 : ℝ) ≤ max ‖(-2 : ℂ)‖ ‖(1 : ℂ)‖
    norm_num
  have hunit : ‖((0, 1) : X)‖ = 1 := by
    change max ‖(0 : ℂ)‖ ‖(1 : ℂ)‖ = 1
    simp
  rw [hunit] at hbound
  norm_num at hfst hbound ⊢
  linarith
