import OMAStatements.S_mo_476699

namespace OMA.X_mo_476699

open Filter Asymptotics Finset

private theorem sum_from_one {M : Type*} [AddCommMonoid M] (u : ℕ → M)
    (h : u 0 = 0) (N : ℕ) :
    (∑ i ∈ range (N+1), u i) = ∑ i ∈ Icc 1 N, u i := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < N+1), h, zero_add,
    Ico_add_one_right_eq_Icc]

theorem result : type_of% @OMA.S_mo_476699.main := by
  intro a ρ hρ hρ₁ h
  let f (n : ℕ) : ℝ := (n : ℝ)^ρ
  let P (n : ℕ) : ℝ := (n : ℝ)^(1-ρ)
  let g (n : ℕ) : ℂ := if n=0 then 0 else a n / (f n : ℂ)
  let B (N : ℕ) := ∑ i ∈ range (N+1), g i
  have hB (N : ℕ) :
      B N = ∑ i ∈ Icc 1 N, a i / (f i : ℂ) := by
    dsimp only [B]
    rw [sum_from_one _ (by simp [g])]
    apply sum_congr rfl
    intro i hi
    simp [g, show i ≠ 0 by have := (mem_Icc.1 hi).1; omega]
  have hsmall : B =o[atTop] P := h.congr_left (fun N => (hB N).symm)
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow hρ.ne']
  have hmono : Monotone f := by
    intro i j hij
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) hρ.le
  have hpMono : Monotone P := by
    intro i j hij
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) (by linarith)
  have hpos (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (by positivity) _
  have hpPos (i : ℕ) : 0 ≤ P i := Real.rpow_nonneg (by positivity) _
  have hsum (N : ℕ) :
      (∑ i ∈ Icc 1 N, a i) = f N • B N -
        ∑ k ∈ range N, (f (k+1)-f k) • B k := by
    have he := sum_range_by_parts f g (N+1)
    rw [Nat.add_sub_cancel] at he
    change (∑ i ∈ range (N+1), f i • g i) =
      f N • B N - ∑ k ∈ range N, (f (k+1)-f k) • B k at he
    rw [← he, sum_from_one _ (by simp [g])]
    apply sum_congr rfl
    intro i hi
    have hi0 : 0 < i := (mem_Icc.1 hi).1
    have hfi : f i ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hi0) _).ne'
    simp only [g, if_neg hi0.ne', Complex.real_smul]
    rw [← mul_div_assoc, mul_comm (f i : ℂ), mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hfi)]
  have htel (N : ℕ) : ∑ k ∈ range N, (f (k+1)-f k) = f N := by
    induction N with
    | zero => simp [hf0]
    | succ N ih => rw [sum_range_succ, ih]; ring
  apply IsLittleO.of_bound
  intro ε hε
  let c := ε/2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hsmall.bound hc)
  let C : ℝ := ∑ k ∈ range M, ‖B k‖
  have htop : Tendsto P atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1-ρ by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_atTop.1 htop (C/c), eventually_ge_atTop 1] with N hC hN
  have hb (k : ℕ) (hk : k ≤ N) : ‖B k‖ ≤ c * P N := by
    by_cases hkM : M ≤ k
    · have he := hM k hkM
      rw [Real.norm_of_nonneg (hpPos k)] at he
      exact he.trans (mul_le_mul_of_nonneg_left (hpMono hk) hc.le)
    · have he : ‖B k‖ ≤ C :=
        single_le_sum (fun j _ => norm_nonneg (B j)) (mem_range.2 (by omega))
      exact he.trans (by simpa [mul_comm] using (div_le_iff₀ hc).1 hC)
  have hd (k : ℕ) : 0 ≤ f (k+1)-f k := sub_nonneg.2 (hmono (by omega))
  have hNpow : f N * P N = (N : ℝ) := by
    dsimp only [f,P]
    rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega)),
      show ρ + (1-ρ) = 1 by ring, Real.rpow_one]
  have hsumBound : ‖∑ k ∈ range N, (f (k+1)-f k) • B k‖ ≤ f N * (c * P N) := by
    calc
      _ ≤ ∑ k ∈ range N, (f (k+1)-f k) * (c * P N) := by
        apply norm_sum_le_of_le
        intro k hk
        rw [norm_smul, Real.norm_of_nonneg (hd k)]
        exact mul_le_mul_of_nonneg_left (hb k ((mem_range.1 hk).le)) (hd k)
      _ = _ := by rw [← sum_mul, htel]
  have hn : 0 ≤ (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg hn, hsum]
  calc
    _ ≤ ‖f N • B N‖ + ‖∑ k ∈ range N, (f (k+1)-f k) • B k‖ := norm_sub_le _ _
    _ ≤ f N * (c * P N) + f N * (c * P N) := by
      apply add_le_add _ hsumBound
      rw [norm_smul, Real.norm_of_nonneg (hpos N)]
      exact mul_le_mul_of_nonneg_left (hb N le_rfl) (hpos N)
    _ = _ := by
      calc
        _ = ε * (f N * P N) := by dsimp [c]; ring
        _ = _ := by rw [hNpow]

end OMA.X_mo_476699

theorem OMA.solution : type_of% @OMA.S_mo_476699.main := OMA.X_mo_476699.result
