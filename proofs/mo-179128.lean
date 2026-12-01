import OMAStatements.S_mo_179128

namespace OMA.X_mo_179128

open Filter Topology

private theorem extendRationals (K : Type*) [NormedField K] [CharZero K] [CompleteSpace K]
    (h : ∀ q : ℚ, ‖(q : K)‖ = ‖(q : ℝ)‖) :
    ∃ f : ℝ →+* K, ∀ x, ‖f x‖ = ‖x‖ := by
  let i : ℚ →+* ℝ := Rat.castHom ℝ
  let g : ℚ →+* K := Rat.castHom K
  have hIso : Isometry g := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (a : K) (b : K) = dist a b
    rw [← Rat.dist_cast a b, dist_eq_norm, dist_eq_norm, ← Rat.cast_sub, ← Rat.cast_sub]
    exact h (a - b)
  have hu : IsUniformInducing i := Rat.isUniformEmbedding_coe_real.isUniformInducing
  have hd : DenseRange i := Rat.denseRange_cast
  let f := IsDenseInducing.extendRingHom hu hd hIso.uniformContinuous
  refine ⟨f, ?_⟩
  have hc : Continuous f := (uniformContinuous_uniformly_extend hu hd hIso.uniformContinuous).continuous
  refine fun x => hd.induction_on x (isClosed_eq hc.norm continuous_norm) ?_
  intro q
  change ‖(hu.isDenseInducing hd).extend g (i q)‖ = ‖i q‖
  rw [IsDenseInducing.extend_eq _ hIso.continuous q]
  exact h q

end OMA.X_mo_179128

theorem OMA.solution : type_of% @OMA.S_mo_179128.main := by
  rintro ⟨K, inst, hchar, v, hcomplete, hrat, _, hultra, _, hprod⟩
  letI : NormedField K := inst
  letI : CharZero K := hchar
  letI : CompleteSpace K := hcomplete
  obtain ⟨f, hf⟩ := OMA.X_mo_179128.extendRationals K hrat
  let s := f (Real.sqrt 2)
  have hs : s ^ 2 = 2 := by
    rw [show s = f (Real.sqrt 2) from rfl, ← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have hunit : (1 + s) * (s - 1) = 1 := by linear_combination hs
  have hnorm : 1 < ‖1 + s‖ := by
    rw [show 1 + s = f (1 + Real.sqrt 2) by simp [s], hf, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hv : ∀ p, v p (1 + s) = 1 := by
    intro p
    have := hultra p 1 1
    have h2 : v p (2 : K) ≤ 1 := by
      simpa only [one_add_one_eq_two, (v p).map_one, max_self] using this
    have hsq := congrArg (v p) hs
    rw [pow_two, AbsoluteValue.map_mul] at hsq
    have hle : v p s ≤ 1 := by
      have hn := (v p).nonneg s
      nlinarith
    have hp := hultra p 1 s
    rw [(v p).map_one, max_eq_left hle] at hp
    have hm := hultra p s (-1)
    rw [(v p).map_neg, (v p).map_one, max_eq_right hle, ← sub_eq_add_neg] at hm
    have hmul := congrArg (v p) hunit
    rw [AbsoluteValue.map_mul, (v p).map_one] at hmul
    have hpos : 0 ≤ v p (1 + s) := (v p).nonneg _
    have hge := mul_le_mul_of_nonneg_left hm hpos
    rw [hmul, mul_one] at hge
    exact le_antisymm hp hge
  have hne : 1 + s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    linarith
  have h := hprod (1 + s) hne
  simp_rw [hv] at h
  have heq := h.unique (hasProd_one (L := SummationFilter.unconditional _))
  have hinv : ‖1 + s‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hnorm
  linarith
