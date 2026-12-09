import OMAStatements.S_mo_390702

open Finset Filter Topology Set
open OMA.S_mo_390702

private def stage (m : ℕ) : ℕ := Nat.log 4 (m+1)

private def start (n : ℕ) : ℕ := 4^n-1

private def shift (m : ℕ) : ℚ := ((m : ℚ)+2)⁻¹

private lemma shift_pos (m : ℕ) : 0 < shift m := by unfold shift; positivity

private lemma shift_lt_one (m : ℕ) : shift m < 1 := by
  rw [shift, inv_lt_one₀ (by positivity)]
  have hm : 0 ≤ (m : ℚ) := Nat.cast_nonneg m
  linarith

private lemma shift_inj {m n : ℕ} (h : shift m = shift n) : m = n := by
  unfold shift at h
  have := add_right_cancel (inv_injective h)
  exact_mod_cast this

private def support (a : ℕ × Fin 2) : PositiveRat :=
  ⟨((stage a.1+(a.2 : ℕ) : ℕ) : ℚ) + shift a.1,
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (shift_pos _)⟩

private lemma floor_support (m : ℕ) (k : Fin 2) :
    ⌊(support (m,k)).val⌋ = ((stage m+(k : ℕ) : ℕ) : ℤ) := by
  apply Int.floor_eq_iff.mpr
  change (((stage m+(k : ℕ) : ℕ) : ℤ) : ℚ) ≤
      ((stage m+(k : ℕ) : ℕ) : ℚ) + shift m ∧
    ((stage m+(k : ℕ) : ℕ) : ℚ) + shift m <
      (((stage m+(k : ℕ) : ℕ) : ℤ) : ℚ) + 1
  push_cast
  constructor <;> linarith [shift_pos m, shift_lt_one m]

private lemma support_injective : Function.Injective support := by
  rintro ⟨m,k⟩ ⟨n,l⟩ h
  have hval := congrArg Subtype.val h
  have hfl := congrArg Int.floor hval
  rw [floor_support, floor_support] at hfl
  have hab : stage m + (k : ℕ) = stage n + (l : ℕ) := by exact_mod_cast hfl
  change ((stage m+(k : ℕ) : ℕ) : ℚ) + shift m =
    ((stage n+(l : ℕ) : ℕ) : ℚ) + shift n at hval
  rw [hab] at hval
  have hmn := shift_inj (add_left_cancel hval)
  subst n
  congr
  exact Fin.ext (by omega)

private abbrev Spare := { r : PositiveRat // r ∉ Set.range support }

private def positiveInteger (m : ℕ) : PositiveRat :=
  ⟨((m+1 : ℕ) : ℚ), by positivity⟩

private lemma integer_spare (m : ℕ) : positiveInteger m ∉ Set.range support := by
  rintro ⟨⟨n,k⟩, h⟩
  have hval := congrArg Subtype.val h
  have hfl := congrArg Int.floor hval
  rw [floor_support] at hfl
  change (((stage n+(k : ℕ) : ℕ) : ℤ)) = ⌊((m+1 : ℕ) : ℚ)⌋ at hfl
  rw [Int.floor_natCast] at hfl
  have hnum : stage n + (k : ℕ) = m+1 := by exact_mod_cast hfl
  change ((stage n+(k : ℕ) : ℕ) : ℚ) + shift n = ((m+1 : ℕ) : ℚ) at hval
  rw [hnum] at hval
  linarith [shift_pos n]

private noncomputable def spareEquiv : ℕ ≃ Spare := by
  have : Infinite Spare := Infinite.of_injective
    (fun n : ℕ => (⟨positiveInteger n, integer_spare n⟩ : Spare)) (by
      intro m n he
      have h : ((m+1 : ℕ) : ℚ) = ((n+1 : ℕ) : ℚ) :=
        congrArg (fun x : Spare => x.1.1) he
      exact Nat.succ.inj (by exact_mod_cast h))
  exact nonempty_equiv_of_countable.some

private def place : (ℕ × Fin 2) ⊕ ℕ → ℕ
  | .inl (m,k) => 3*m+(k : ℕ)
  | .inr m => 3*m+2

private lemma place_bijective : Function.Bijective place := by
  constructor
  · rintro (⟨m,k⟩ | m) (⟨n,l⟩ | n) h
    · change 3*m+(k : ℕ) = 3*n+(l : ℕ) at h
      have hm : m = n := by have := k.isLt; have := l.isLt; omega
      subst n
      have hk : k = l := Fin.ext (by omega)
      subst l
      rfl
    · change 3*m+(k : ℕ) = 3*n+2 at h
      have := k.isLt
      omega
    · change 3*m+2 = 3*n+(l : ℕ) at h
      have := l.isLt
      omega
    · change 3*m+2 = 3*n+2 at h
      congr
      omega
  · intro i
    by_cases h : i % 3 < 2
    · refine ⟨.inl (i/3, ⟨i%3,h⟩), ?_⟩
      change 3*(i/3)+i%3 = i
      omega
    · refine ⟨.inr (i/3), ?_⟩
      change 3*(i/3)+2 = i
      omega

private noncomputable def enumeration : ℕ ≃ PositiveRat := by
  classical
  exact (Equiv.ofBijective place place_bijective).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective support support_injective) spareEquiv).trans
      (Equiv.Set.sumCompl (Set.range support)))

private lemma enumeration_at (m : ℕ) (k : Fin 2) :
    enumeration (3*m+(k : ℕ)) = support (m,k) := by
  classical
  have h : (Equiv.ofBijective place place_bijective).symm (3*m+(k : ℕ)) =
      Sum.inl (m,k) := by
    change (Equiv.ofBijective place place_bijective).symm
      ((Equiv.ofBijective place place_bijective) (Sum.inl (m,k))) = _
    exact (Equiv.ofBijective place place_bijective).symm_apply_apply _
  simp [enumeration, h]
  rfl

private noncomputable def coefficients (i : ℕ) : ℂ :=
  if i%3 = 0 then -(3 : ℂ)/4^stage (i/3)
  else if i%3 = 1 then (1 : ℂ)/4^stage (i/3) else 0

private noncomputable abbrev t (z : ℂ) := term enumeration coefficients z

private noncomputable def factor (z : ℂ) (m : ℕ) : ℂ :=
  (z/4)^stage m * z^((shift m : ℚ) : ℂ)

private lemma support_power {z : ℂ} (hz : z ≠ 0) (m : ℕ) (k : Fin 2) :
    z^(((support (m,k)).val : ℚ) : ℂ) =
      z^stage m * z^(k : ℕ) * z^((shift m : ℚ) : ℂ) := by
  change z^(((((stage m+(k : ℕ) : ℕ) : ℚ) + shift m) : ℚ) : ℂ) = _
  rw [Rat.cast_add, Rat.cast_natCast, Complex.cpow_add _ _ hz, Complex.cpow_natCast, pow_add]

private lemma first_term {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    t z (3*m) = (-3 : ℂ) * factor z m := by
  have hd : (3*m)/3 = m := by omega
  have hm : (3*m)%3 = 0 := by omega
  have he : enumeration (3*m) = support (m,0) := by
    simpa using enumeration_at m 0
  change term enumeration coefficients z _ = _
  unfold term
  rw [he, support_power hz]
  simp only [coefficients, hd, hm, if_true, factor, div_pow, Fin.val_zero, pow_zero, mul_one]
  ring

private lemma second_term {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    t z (3*m+1) = z * factor z m := by
  have hd : (3*m+1)/3 = m := by omega
  have hm : (3*m+1)%3 = 1 := by omega
  have he : enumeration (3*m+1) = support (m,1) := by
    simpa using enumeration_at m 1
  change term enumeration coefficients z _ = _
  unfold term
  rw [he, support_power hz]
  simp [coefficients, hd, hm, factor, div_pow]
  ring

private lemma filler_term (z : ℂ) (m : ℕ) : t z (3*m+2) = 0 := by
  have hm : (3*m+2)%3 = 2 := by omega
  simp [term, coefficients, hm]

private lemma triple_sum {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    t z (3*m) + t z (3*m+1) = (z-3) * factor z m := by
  rw [first_term hz, second_term hz]
  ring

private noncomputable def partialSum (z : ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range i, t z j

private lemma partial_step (z : ℂ) (i : ℕ) :
    partialSum z (i+1) = partialSum z i + t z i := Finset.sum_range_succ _ _

private lemma partial_at_triples {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    partialSum z (3*m) = ∑ j ∈ Finset.range m, (z-3) * factor z j := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    rw [show 3*(m+1) = 3*m+2+1 by omega,
      partial_step, filler_term, add_zero,
      partial_step, partial_step, add_assoc, triple_sum hz, ih, Finset.sum_range_succ]

private lemma stage_bounds (m : ℕ) : 4^stage m ≤ m+1 ∧ m+1 < 4^(stage m+1) :=
  ⟨Nat.pow_log_le_self _ (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩

private lemma stage_on (n m : ℕ) (h : m ∈ Finset.Ico (start n) (start (n+1))) :
    stage m = n := by
  have hh := Finset.mem_Ico.mp h
  unfold start at hh
  have h₀ : 0 < (4 : ℕ)^n := by positivity
  have h₁ : 0 < (4 : ℕ)^(n+1) := by positivity
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

private lemma start_tendsto : Tendsto start atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 4)).eventually
    (eventually_ge_atTop (b+1))] with n hn
  unfold start
  omega

private lemma stage_tendsto : Tendsto stage atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (start b)] with m hm
  have hp : 0 < (4 : ℕ)^b := by positivity
  unfold start at hm
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)

private lemma norm_shift_power (z : ℂ) (m : ℕ) :
    ‖z^((shift m : ℚ) : ℂ)‖ = ‖z‖^((shift m : ℚ) : ℝ) := by
  rw [← Complex.ofReal_ratCast, Complex.norm_cpow_real]

private lemma factor_norm (z : ℂ) (m : ℕ) :
    ‖factor z m‖ = (‖z‖/4)^stage m * ‖z^((shift m : ℚ) : ℂ)‖ := by
  simp only [factor, norm_mul, norm_pow, norm_div, Complex.norm_ofNat]

private lemma partial_three_zero (m : ℕ) : partialSum 3 (3*m) = 0 := by
  rw [partial_at_triples (by norm_num : (3 : ℂ) ≠ 0)]
  simp

private lemma partial_three_norm (i : ℕ) :
    ‖partialSum 3 i‖ ≤ 9 * (3/4 : ℝ)^stage (i/3) := by
  let m := i/3
  have hx : ‖(3 : ℂ)^((shift m : ℚ) : ℂ)‖ ≤ 3 := by
    rw [norm_shift_power]
    norm_num
    have hlt : ((shift m : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (shift_lt_one m).le
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hlt
  have hnorm : ‖t 3 (3*m)‖ ≤ 9 * (3/4 : ℝ)^stage m := by
    rw [first_term (by norm_num : (3 : ℂ) ≠ 0), norm_mul, factor_norm]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hx (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) (stage m))]
  have hc : i = 3*m ∨ i = 3*m+1 ∨ i = 3*m+2 := by dsimp [m]; omega
  change ‖partialSum 3 i‖ ≤ 9 * (3/4 : ℝ)^stage m
  rcases hc with hi | hi | hi
  · rw [hi, partial_three_zero, norm_zero]
    positivity
  · rw [hi, partial_step, partial_three_zero, zero_add]
    exact hnorm
  · rw [hi, partial_step, partial_step, partial_three_zero, zero_add,
      triple_sum (by norm_num : (3 : ℂ) ≠ 0)]
    simp
    positivity

private lemma converges_three : (3 : ℂ) ∈ convergenceSet enumeration coefficients := by
  refine ⟨by norm_num [Complex.mem_slitPlane_iff], 0, ?_⟩
  change Tendsto (partialSum 3) atTop (𝓝 0)
  have hdiv : Tendsto (fun i : ℕ => i/3) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (3*b)] with i hi
    omega
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) < 1)).comp
    (stage_tendsto.comp hdiv)
  exact squeeze_zero_norm partial_three_norm (by simpa [Function.comp_def] using hpow.const_mul 9)

private lemma shift_tendsto :
    Tendsto (fun m : ℕ => ((shift m : ℚ) : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  convert h.inv_tendsto_atTop using 1
  ext m
  simp [shift]

private lemma shift_power_tendsto {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun m : ℕ => z^((shift m : ℚ) : ℂ)) atTop (𝓝 1) := by
  have hc : Continuous (fun x : ℝ => Complex.exp (Complex.log z * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  simpa [Function.comp_def, Complex.cpow_def_of_ne_zero hz] using
    (hc.continuousAt (x := 0)).tendsto.comp shift_tendsto

private lemma block_increment {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    partialSum z (3*start (n+1)) - partialSum z (3*start n) =
      ((z-3) * (z/4)^n) *
        ∑ m ∈ Finset.Ico (start n) (start (n+1)), z^((shift m : ℚ) : ℂ) := by
  have hle : start n ≤ start (n+1) := by
    unfold start
    rw [pow_succ]
    omega
  rw [partial_at_triples hz, partial_at_triples hz, ← Finset.sum_Ico_eq_sub _ hle,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [factor, stage_on n m hm, mul_assoc]

private lemma block_card (n : ℕ) :
    (Finset.Ico (start n) (start (n+1))).card = 3 * 4^n := by
  rw [Nat.card_Ico]
  unfold start
  have hp : 0 < (4 : ℕ)^n := by positivity
  rw [pow_succ]
  omega

private lemma large_blocks {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ∀ᶠ n : ℕ in atTop, ‖z-3‖ / 2 ≤
      ‖partialSum z (3*start (n+1)) - partialSum z (3*start n)‖ := by
  have hz₀ : z ≠ 0 := by intro h; norm_num [h] at hz
  have hlim : Tendsto (fun m : ℕ => (z^((shift m : ℚ) : ℂ)).re) atTop (𝓝 1) := by
    simpa only [Complex.one_re, Function.comp_def] using
      (Complex.continuous_re.continuousAt (x := 1)).tendsto.comp (shift_power_tendsto hz₀)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1)))
  filter_upwards [start_tendsto.eventually (eventually_ge_atTop B)] with n hn
  rw [block_increment hz₀]
  let S := Finset.Ico (start n) (start (n+1))
  have hsum : (S.card : ℝ) * (1/2) ≤ ‖∑ m ∈ S, z^((shift m : ℚ) : ℂ)‖ := by
    calc
      _ = ∑ _m ∈ S, (1/2 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ m ∈ S, (z^((shift m : ℚ) : ℂ)).re :=
        Finset.sum_le_sum fun m hm => (hB m (hn.trans (Finset.mem_Ico.mp hm).1)).le
      _ = (∑ m ∈ S, z^((shift m : ℚ) : ℂ)).re := by
        exact (map_sum Complex.reAddGroupHom _ _).symm
      _ ≤ _ := Complex.re_le_norm _
  have hfac : ‖z-3‖ / (4 : ℝ)^n ≤ ‖(z-3) * (z/4)^n‖ := by
    simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, div_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
      (by positivity)
  have hcard : (S.card : ℝ) = 3 * (4 : ℝ)^n := by exact_mod_cast block_card n
  rw [norm_mul]
  refine le_trans ?_ (mul_le_mul hfac hsum (by positivity) (norm_nonneg _))
  rw [hcard]
  have hpos : (0 : ℝ) < 4^n := by positivity
  calc
    ‖z - 3‖ / 2 ≤ ‖z - 3‖ * (3 / 2) := by linarith [norm_nonneg (z - 3)]
    _ = _ := by field_simp

private lemma not_converge_outside {z : ℂ} (hz : 1 ≤ ‖z‖) (hz3 : z ≠ 3) :
    z ∉ convergenceSet enumeration coefficients := by
  rintro ⟨_,L,hL⟩
  have h : Tendsto (partialSum z) atTop (𝓝 L) := hL
  have h₁ : Tendsto (fun n => 3*start n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) start_tendsto
  have h₂ : Tendsto (fun n => 3*start (n+1)) atTop atTop :=
    h₁.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n => partialSum z (3*start (n+1)) -
      partialSum z (3*start n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (h.comp h₂).sub (h.comp h₁)
  have hpos : 0 < ‖z - 3‖ / 2 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz3)) (by norm_num)
  have hsmall := (Metric.tendsto_nhds.mp hd) (‖z - 3‖ / 2) hpos
  have hwrong : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hsmall, large_blocks hz] with n hlt hge
    rw [dist_zero_right] at hlt
    exact (not_lt_of_ge hge) hlt
  exact hwrong.exists.choose_spec

private lemma from_triple_limits {u : ℕ → ℂ} {L : ℂ}
    (hb : Tendsto (fun m : ℕ ↦ ∑ i ∈ range (3*m), u i) atTop (𝓝 L))
    (h0 : Tendsto (fun m : ℕ ↦ u (3*m)) atTop (𝓝 0))
    (h1 : Tendsto (fun m : ℕ ↦ u (3*m+1)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, u i) atTop (𝓝 L) := by
  have hdiv : Tendsto (fun i : ℕ ↦ i/3) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (3*b)] with i hi
    omega
  let p (N : ℕ) := ∑ i ∈ range N, u i
  have hrest (i : ℕ) : ‖p i - p (3*(i/3))‖ ≤ ‖u (3*(i/3))‖ + ‖u (3*(i/3)+1)‖ := by
    let m := i/3
    have hi : i = 3*m ∨ i = 3*m+1 ∨ i = 3*m+2 := by dsimp [m]; omega
    change ‖p i - p (3*m)‖ ≤ ‖u (3*m)‖ + ‖u (3*m+1)‖
    rcases hi with hi | hi | hi
    · rw [hi, sub_self, norm_zero]
      positivity
    · rw [hi, show p (3*m+1) = p (3*m) + u (3*m) from sum_range_succ _ _,
        add_sub_cancel_left]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [hi, show p (3*m+2) = p (3*m+1) + u (3*m+1) from sum_range_succ _ _,
        show p (3*m+1) = p (3*m) + u (3*m) from sum_range_succ _ _, add_assoc, add_sub_cancel_left]
      exact norm_add_le _ _
  have hr : Tendsto (fun i : ℕ ↦ p i - p (3*(i/3))) atTop (𝓝 0) := by
    apply squeeze_zero_norm hrest
    simpa only [norm_zero, zero_add, Function.comp_def] using ((h0.comp hdiv).norm.add (h1.comp hdiv).norm)
  have h := hr.add (hb.comp hdiv)
  change Tendsto (fun i : ℕ ↦ p i - p (3*(i/3)) + p (3*(i/3))) atTop (𝓝 (0 + L)) at h
  simpa only [sub_add_cancel, zero_add] using h

private lemma factor_summable {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun m ↦ ‖factor z m‖) := by
  let S (n : ℕ) : Finset ℕ := Ico (start n) (start (n+1))
  have hS (m : ℕ) : ∃! n, m ∈ (S n : Set ℕ) := by
    have hb := stage_bounds m
    refine ⟨stage m, ?_, fun n hn ↦ (stage_on n m hn).symm⟩
    simp only [S, mem_coe, Finset.mem_Ico, start]
    have hpos : 0 < (4 : ℕ)^stage m := by positivity
    have hpos' : 0 < (4 : ℕ)^(stage m+1) := by positivity
    omega
  apply (summable_partition (s := fun n ↦ (S n : Set ℕ)) (fun m ↦ norm_nonneg (factor z m)) hS).mpr
  refine ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
  have hg := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 3
  apply hg.of_nonneg_of_le
  · exact fun n ↦ tsum_nonneg (fun _ ↦ norm_nonneg _)
  · intro n
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _m : ↥(S n), (‖z‖ / 4)^n := by
        apply Finset.sum_le_sum
        intro m _
        rw [factor_norm, stage_on n m m.property]
        have hshift : ‖z^((shift m : ℚ) : ℂ)‖ ≤ 1 := by
          rw [norm_shift_power]
          exact Real.rpow_le_one (norm_nonneg _) hz.le (by exact_mod_cast (shift_pos m).le)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ (‖z‖ / 4)^n)
      _ = 3 * ‖z‖^n := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        change ((S n).card : ℝ) * (‖z‖ / 4)^n = _
        have hc : ((S n).card : ℝ) = 3 * (4 : ℝ)^n := by exact_mod_cast block_card n
        rw [hc, div_pow]
        field_simp

private lemma converges_inside {z : ℂ} (hz : z ∈ Complex.slitPlane) (hr : ‖z‖ < 1) :
    z ∈ convergenceSet enumeration coefficients := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hsn := factor_summable hr
  have hs : Summable (factor z) := hsn.of_norm
  have h₀ : Tendsto (fun m : ℕ ↦ t z (3*m)) atTop (𝓝 0) := by
    simpa only [first_term hz0, mul_zero] using hs.tendsto_atTop_zero.const_mul (-3)
  have h₁ : Tendsto (fun m : ℕ ↦ t z (3*m+1)) atTop (𝓝 0) := by
    simpa only [second_term hz0, mul_zero] using hs.tendsto_atTop_zero.const_mul z
  refine ⟨hz, ∑' m, (z-3) * factor z m, from_triple_limits ?_ h₀ h₁⟩
  change Tendsto (fun m ↦ partialSum z (3*m)) atTop _
  simp_rw [partial_at_triples hz0]
  exact (hs.mul_left (z-3)).hasSum.tendsto_sum_nat

private lemma disconnected_witness :
    convergenceSet enumeration coefficients = {z | z ∈ Complex.slitPlane ∧ (‖z‖ < 1 ∨ z = 3)} ∧
    (interior (convergenceSet enumeration coefficients)).Nonempty ∧
    ¬ IsPathConnected (convergenceSet enumeration coefficients) := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      by_cases hz : ‖z‖ < 1
      · exact Or.inl hz
      · exact Or.inr (by by_contra hz3; exact not_converge_outside (le_of_not_gt hz) hz3 h)
    · rintro ⟨hz, hz' | rfl⟩
      · exact converges_inside hz hz'
      · exact converges_three
  · let U : Set ℂ := Complex.slitPlane ∩ {z | ‖z‖ < 1}
    have ho : IsOpen U := Complex.isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)
    have hs : U ⊆ convergenceSet enumeration coefficients :=
      fun _ hz ↦ converges_inside hz.1 hz.2
    exact ⟨(1/2 : ℂ), (ho.subset_interior_iff.mpr hs)
      (by norm_num [U, Complex.mem_slitPlane_iff, Complex.norm_div])⟩
  · intro hp
    have hpre := (hp.isConnected.isPreconnected.image (fun z : ℂ ↦ ‖z‖)
      continuous_norm.continuousOn).ordConnected
    have hsmall : (1/2 : ℂ) ∈ convergenceSet enumeration coefficients :=
      converges_inside (by norm_num [Complex.mem_slitPlane_iff]) (by norm_num [Complex.norm_div])
    have h₁ : (1/2 : ℝ) ∈ (fun z : ℂ ↦ ‖z‖) '' convergenceSet enumeration coefficients :=
      ⟨1/2, hsmall, by norm_num [Complex.norm_div]⟩
    have h₃ : (3 : ℝ) ∈ (fun z : ℂ ↦ ‖z‖) '' convergenceSet enumeration coefficients :=
      ⟨3, converges_three, by norm_num⟩
    obtain ⟨z,hz,he⟩ := hpre.out h₁ h₃ (by norm_num : (2 : ℝ) ∈ Set.Icc (1/2) 3)
    change ‖z‖ = 2 at he
    have hz3 : z ≠ 3 := by
      intro h
      norm_num [h] at he
    exact not_converge_outside (by rw [he]; norm_num) hz3 hz

private def conditionalSupport (a : ℕ × Fin 2) : PositiveRat :=
  ⟨shift (2 * a.1 + (a.2 : ℕ)), shift_pos _⟩

private lemma conditionalSupport_injective : Function.Injective conditionalSupport := by
  rintro ⟨m,k⟩ ⟨n,l⟩ h
  have he : 2 * m + (k : ℕ) = 2 * n + (l : ℕ) := shift_inj (congrArg Subtype.val h)
  have hk := k.isLt
  have hl := l.isLt
  have hmn : m = n := by omega
  subst n
  have hkl : k = l := Fin.ext (by omega)
  subst l
  rfl

private lemma conditionalSpare (m : ℕ) : positiveInteger m ∉ Set.range conditionalSupport := by
  rintro ⟨a, h⟩
  have hq : shift (2 * a.1 + (a.2 : ℕ)) = ((m+1 : ℕ) : ℚ) := congrArg Subtype.val h
  have hle : (1 : ℚ) ≤ ((m+1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m
  exact (not_lt_of_ge hle) (hq ▸ shift_lt_one _)

private noncomputable def conditionalEnumeration : ℕ ≃ PositiveRat := by
  classical
  let A := { r : PositiveRat // r ∉ Set.range conditionalSupport }
  have : Infinite A := Infinite.of_injective
    (fun n : ℕ ↦ (⟨positiveInteger n, conditionalSpare n⟩ : A)) (by
      intro m n he
      have h := congrArg (fun x : A ↦ x.1.1) he
      change ((m+1 : ℕ) : ℚ) = ((n+1 : ℕ) : ℚ) at h
      exact Nat.succ.inj (by exact_mod_cast h))
  let spare : ℕ ≃ A := nonempty_equiv_of_countable.some
  exact (Equiv.ofBijective place place_bijective).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective conditionalSupport conditionalSupport_injective) spare).trans
      (Equiv.Set.sumCompl (Set.range conditionalSupport)))

private lemma conditional_at (m : ℕ) (k : Fin 2) :
    conditionalEnumeration (3*m+(k : ℕ)) = conditionalSupport (m,k) := by
  classical
  have h : (Equiv.ofBijective place place_bijective).symm (3*m+(k : ℕ)) =
      Sum.inl (m,k) := by
    change (Equiv.ofBijective place place_bijective).symm
      ((Equiv.ofBijective place place_bijective) (Sum.inl (m,k))) = _
    exact (Equiv.ofBijective place place_bijective).symm_apply_apply _
  simp [conditionalEnumeration, h]
  rfl

private noncomputable def amplitude (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private lemma amplitude_pos (m : ℕ) : 0 < amplitude m := by unfold amplitude; positivity

private lemma amplitude_tendsto : Tendsto amplitude atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma amplitude_sq_summable : Summable (fun m ↦ amplitude m ^ 2) := by
  have h : Summable (fun m : ℕ ↦ 1 / (m : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  simpa only [amplitude, div_pow, one_pow, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr h

private noncomputable def conditionalCoeff (i : ℕ) : ℂ :=
  if i % 3 = 0 then (amplitude (i/3) : ℂ)
  else if i % 3 = 1 then -(amplitude (i/3) : ℂ) else 0

private noncomputable abbrev ct (z : ℂ) := term conditionalEnumeration conditionalCoeff z

private noncomputable def closePower (z : ℂ) (m k : ℕ) : ℂ :=
  z ^ ((shift (2*m+k) : ℚ) : ℂ)

private lemma ct_zero (z : ℂ) (m : ℕ) :
    ct z (3*m) = (amplitude m : ℂ) * closePower z m 0 := by
  have he : conditionalEnumeration (3*m) = conditionalSupport (m,0) := by
    simpa using conditional_at m 0
  unfold ct term
  rw [he]
  simp [conditionalCoeff, closePower, conditionalSupport, show (3*m)%3 = 0 by omega,
    show (3*m)/3 = m by omega]

private lemma ct_one (z : ℂ) (m : ℕ) :
    ct z (3*m+1) = -(amplitude m : ℂ) * closePower z m 1 := by
  have he : conditionalEnumeration (3*m+1) = conditionalSupport (m,1) := by
    simpa using conditional_at m 1
  unfold ct term
  rw [he]
  simp [conditionalCoeff, closePower, conditionalSupport, show (3*m+1)%3 = 1 by omega,
    show (3*m+1)/3 = m by omega]

private lemma ct_two (z : ℂ) (m : ℕ) : ct z (3*m+2) = 0 := by
  simp [term, conditionalCoeff, show (3*m+2)%3 = 2 by omega]

private lemma closePower_tendsto {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    Tendsto (fun m ↦ closePower z m k) atTop (𝓝 1) :=
  (shift_power_tendsto hz).comp
    (tendsto_atTop_mono (fun m ↦ show m ≤ 2*m+k by omega) tendsto_id)

private lemma closePower_error {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ,
      ‖closePower z m k - 1‖ ≤ (2 * ‖Complex.log z‖) * amplitude m := by
  have h : Tendsto (fun j ↦ ‖Complex.log z‖ * ((shift j : ℚ) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using shift_tendsto.const_mul ‖Complex.log z‖
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.eventually (eventually_lt_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop b] with m hm
  intro k
  have hs : ((shift (2*m+k) : ℚ) : ℝ) ≤ amplitude m := by
    simp only [shift, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, amplitude, one_div]
    apply inv_anti₀ (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hnorm : ‖Complex.log z * ((shift (2*m+k) : ℚ) : ℂ)‖ =
      ‖Complex.log z‖ * ((shift (2*m+k) : ℚ) : ℝ) := by
    rw [norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_of_nonneg (by exact_mod_cast (shift_pos (2*m+k)).le)]
  have hn : ‖Complex.log z * ((shift (2*m+k) : ℚ) : ℂ)‖ ≤ 1 := by
    rw [hnorm]
    exact (hb _ (by omega)).le
  rw [closePower, Complex.cpow_def_of_ne_zero hz]
  exact (Complex.norm_exp_sub_one_le hn).trans (by
    rw [hnorm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity))

private noncomputable def trip (z : ℂ) (m : ℕ) : ℂ :=
  (amplitude m : ℂ) * (closePower z m 0 - closePower z m 1)

private lemma trip_summable {z : ℂ} (hz : z ≠ 0) : Summable (trip z) := by
  apply (amplitude_sq_summable.mul_left (4 * ‖Complex.log z‖)).of_norm_bounded_eventually_nat
  filter_upwards [closePower_error hz] with m hm
  have hdiff : ‖closePower z m 0 - closePower z m 1‖ ≤
      (2 * ‖Complex.log z‖) * amplitude m + (2 * ‖Complex.log z‖) * amplitude m :=
    (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add (hm 0)
      (by simpa only [norm_sub_rev (1 : ℂ)] using hm 1))
  rw [trip, norm_mul, Complex.norm_real, Real.norm_of_nonneg (amplitude_pos m).le]
  exact (mul_le_mul_of_nonneg_left hdiff (amplitude_pos m).le).trans_eq (by ring)

private lemma partial_ct (z : ℂ) (m : ℕ) :
    (∑ i ∈ range (3*m), ct z i) = ∑ j ∈ range m, trip z j := by
  have step (i : ℕ) : (∑ j ∈ range (i+1), ct z j) =
      (∑ j ∈ range i, ct z j) + ct z i := sum_range_succ _ _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1) = 3*m+2+1 by omega, step, ct_two, add_zero, step, step, ih,
      sum_range_succ, ct_zero, ct_one, trip]
    ring

private lemma ct_converges {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ∈ convergenceSet conditionalEnumeration conditionalCoeff := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have ha : Tendsto (fun m ↦ (amplitude m : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp amplitude_tendsto
  have h₀ : Tendsto (fun m ↦ ct z (3*m)) atTop (𝓝 0) := by
    simpa only [ct_zero, zero_mul] using ha.mul (closePower_tendsto hz₀ 0)
  have h₁ : Tendsto (fun m ↦ ct z (3*m+1)) atTop (𝓝 0) := by
    simpa only [ct_one, neg_zero, zero_mul] using ha.neg.mul (closePower_tendsto hz₀ 1)
  refine ⟨hz, ∑' m, trip z m, from_triple_limits ?_ h₀ h₁⟩
  simpa only [partial_ct] using (trip_summable hz₀).hasSum.tendsto_sum_nat

private lemma ct_not_absolute {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ¬ Summable (fun i ↦ ‖ct z i‖) := by
  intro h
  have hsub := h.comp_injective (i := fun m : ℕ ↦ 3*m) (by
    intro a b hab
    change 3*a = 3*b at hab
    omega)
  have hlim : Tendsto (fun m ↦ ‖closePower z m 0‖) atTop (𝓝 1) := by
    simpa only [norm_one] using (closePower_tendsto (Complex.slitPlane_ne_zero hz) 0).norm
  have hs : Summable (fun m ↦ (1/2 : ℝ) * amplitude m) := by
    apply hsub.of_norm_bounded_eventually_nat
    filter_upwards [hlim.eventually (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1))]
      with m hm
    change ‖(1/2 : ℝ) * amplitude m‖ ≤ ‖ct z (3*m)‖
    rw [Real.norm_of_nonneg (by positivity [amplitude_pos m]), ct_zero, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (amplitude_pos m).le, mul_comm (1/2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hm.le (amplitude_pos m).le
  have ha : Summable amplitude := by
    simpa only [← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul] using hs.mul_left (2 : ℝ)
  change Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) at ha
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff
    (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp
    (by simpa only [Nat.cast_add, Nat.cast_one] using ha))

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_390702.main := by
  refine ⟨?_, ⟨enumeration, coefficients, disconnected_witness⟩⟩
  have hset : convergenceSet conditionalEnumeration conditionalCoeff = Complex.slitPlane :=
    Set.Subset.antisymm (fun _ hz ↦ hz.1) (fun _ hz ↦ ct_converges hz)
  refine ⟨conditionalEnumeration, conditionalCoeff, hset, fun _ ↦ ct_not_absolute, ?_⟩
  rw [show {z | z ∈ convergenceSet conditionalEnumeration conditionalCoeff ∧
      ¬ Summable (fun n ↦ ‖ct z n‖)} = Complex.slitPlane from
    Set.Subset.antisymm (fun _ hz ↦ hset ▸ hz.1) (fun _ hz ↦ ⟨hset.symm ▸ hz, ct_not_absolute hz⟩)]
  exact Complex.isOpen_slitPlane.measure_pos volume ⟨1, by norm_num [Complex.mem_slitPlane_iff]⟩
