import OMAStatements.S_mo_489870

namespace OMA.S_mo_489870

open Filter Finset Polynomial
open scoped Topology fwdDiff

private noncomputable def block (p : ℕ) : Polynomial ℤ :=
  ∏ r ∈ Ico 1 p, (X + C (r : ℤ))

private noncomputable def numerator (p : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | m + 1 =>
    -(taylor (p : ℤ) (numerator p m) - numerator p m) -
      (taylor ((p : ℤ) * m) (block p) + 1) * numerator p m

-- This divisibility bound increases under the difference recurrence.
private def exponent (m d : ℕ) : ℕ := (m + 1 - d) / 2

private lemma block_eval (p : ℕ) (x : ℤ) :
    (block p).eval x = ∏ r ∈ Ico 1 p, (x + (r : ℤ)) := by
  simp [block, eval_prod]

private lemma dvd_const_block (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (p : ℤ) ∣ ((taylor ((p : ℤ) * m) (block p) + 1)).coeff 0 := by
  rw [coeff_add, taylor_coeff_zero, coeff_one_zero, block_eval]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simp

private lemma dvd_coeff_shift_sub (p m d : ℕ) (A : Polynomial ℤ)
    (hA : ∀ d, (p : ℤ) ^ exponent m d ∣ A.coeff d) :
    (p : ℤ) ^ exponent (m + 1) d ∣ (taylor (p : ℤ) A - A).coeff d := by
  have hzero : A.coeff d = (hasseDeriv d A).eval 0 := by
    rw [← taylor_coeff, taylor_zero]
  rw [coeff_sub, taylor_coeff, hzero, eval_eq_sum_range, eval_eq_sum_range, ← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  by_cases hz : j = 0
  · simp [hz]
  simp only [zero_pow hz, mul_zero, sub_zero, hasseDeriv_coeff, Nat.add_comm j d]
  have hpow : exponent (m + 1) d ≤ exponent m (d + j) + j := by
    unfold exponent
    omega
  refine (pow_dvd_pow _ hpow).trans ?_
  rw [pow_add]
  exact mul_dvd_mul ((hA (d + j)).mul_left _) (dvd_refl _)

private lemma dvd_coeff_block_mul (p m d : ℕ) [Fact p.Prime] (A : Polynomial ℤ)
    (hA : ∀ d, (p : ℤ) ^ exponent m d ∣ A.coeff d) :
    (p : ℤ) ^ exponent (m + 1) d ∣
      ((taylor ((p : ℤ) * m) (block p) + 1) * A).coeff d := by
  rw [coeff_mul]
  apply dvd_sum
  intro ij hij
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases h0 : ij.1 = 0
  · have hle : exponent (m + 1) d ≤ 1 + exponent m ij.2 := by
      unfold exponent
      omega
    refine (pow_dvd_pow _ hle).trans ?_
    rw [pow_add, pow_one, h0]
    exact mul_dvd_mul (dvd_const_block p m) (hA _)
  · have hle : exponent (m + 1) d ≤ exponent m ij.2 := by
      unfold exponent
      omega
    exact ((pow_dvd_pow _ hle).trans (hA _)).mul_left _

private lemma dvd_numerator (p : ℕ) [Fact p.Prime] (m d : ℕ) :
    (p : ℤ) ^ exponent m d ∣ (numerator p m).coeff d := by
  induction m generalizing d with
  | zero =>
    have h : exponent 0 d = 0 := by unfold exponent; omega
    simp [h]
  | succ m ih =>
    rw [numerator, coeff_sub, coeff_neg]
    exact dvd_sub (dvd_neg.mpr (dvd_coeff_shift_sub p m d _ ih))
      (dvd_coeff_block_mul p m d _ ih)

private def blockValue (p x : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (p * x + r)

private lemma eval_block_mul (p x : ℕ) :
    (block p).eval ((p : ℤ) * x) = (blockValue p x : ℤ) := by
  simp [block_eval, blockValue]

private lemma norm_blockValue (p : ℕ) [Fact p.Prime] (x : ℕ) :
    ‖(blockValue p x : ℚ_[p])‖ = 1 := by
  rw [blockValue, Nat.cast_prod, norm_prod]
  apply prod_eq_one
  intro r hr
  apply Padic.norm_natCast_eq_one_iff.mpr
  have hr' := Finset.mem_Ico.mp hr
  refine (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦ ?_
  have h : p ∣ r := (Nat.dvd_add_iff_right (dvd_mul_right p x)).mpr hd
  exact (not_le_of_gt hr'.2) (Nat.le_of_dvd (by omega) h)

private lemma factorial_blocks (p : ℕ) [Fact p.Prime] (l : ℕ) :
    (p * l).factorial = (p ^ l * l.factorial) * (∏ j ∈ range l, blockValue p j) := by
  have hp := (Fact.out : p.Prime).pos
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show p * (l + 1) = p * l + p by ring, ← Finset.prod_Ico_id_eq_factorial,
      ← Finset.prod_Ico_consecutive _ (show 1 ≤ p * l + 1 by omega)
        (show p * l + 1 ≤ p * l + p + 1 by omega),
      Finset.prod_Ico_id_eq_factorial, ih,
      show p * l + p + 1 = (p * l + p) + 1 by rfl,
      Finset.prod_Ico_succ_top (show p * l + 1 ≤ p * l + p by omega)]
    rw [show p * l + 1 = 1 + p * l by omega,
      show p * l + p = p + p * l by omega,
      ← Finset.prod_Ico_add (fun k : ℕ ↦ k) 1 p (p * l)]
    simp only [blockValue, prod_range_succ, Nat.factorial_succ, pow_succ]
    ring

private noncomputable def denom (p : ℕ) [Fact p.Prime] (x m : ℕ) : ℚ_[p] :=
  ∏ j ∈ range m, (blockValue p (x + j) : ℚ_[p])

private noncomputable def samples (p : ℕ) [Fact p.Prime] (x : ℕ) : ℚ_[p] :=
  (-1) ^ x / denom p 0 x

private lemma denom_norm (p : ℕ) [Fact p.Prime] (x m : ℕ) :
    ‖denom p x m‖ = 1 := by
  simp [denom, norm_prod, norm_blockValue]

private lemma denom_ne (p : ℕ) [Fact p.Prime] (x m : ℕ) :
    denom p x m ≠ 0 := by
  exact norm_ne_zero_iff.mp (by simp [denom_norm])

private lemma denom_succ (p : ℕ) [Fact p.Prime] (x m : ℕ) :
    denom p x (m + 1) = denom p x m * (blockValue p (x + m) : ℚ_[p]) := by
  simp [denom, prod_range_succ]

private lemma denom_succ' (p : ℕ) [Fact p.Prime] (x m : ℕ) :
    denom p x (m + 1) = denom p (x + 1) m * (blockValue p x : ℚ_[p]) := by
  unfold denom
  rw [prod_range_succ']
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [show x + (j + 1) = x + 1 + j by omega]

private lemma norm_samples (p : ℕ) [Fact p.Prime] (x : ℕ) :
    ‖samples p x‖ = 1 := by
  simp [samples, denom_norm, norm_div, norm_pow]

private lemma samples_succ (p : ℕ) [Fact p.Prime] (x : ℕ) :
    samples p (x + 1) = -samples p x / (blockValue p x : ℚ_[p]) := by
  simp [samples, denom_succ, pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm]

private noncomputable def numeratorAt (p m x : ℕ) : ℤ :=
  (numerator p m).eval ((p : ℤ) * x)

private lemma eval_numerator_succ (p m x : ℕ) :
    numeratorAt p (m + 1) x =
      -numeratorAt p m (x + 1) - (blockValue p (x + m) : ℤ) * numeratorAt p m x := by
  unfold numeratorAt
  rw [numerator]
  simp only [eval_sub, eval_neg, eval_mul, eval_add, eval_one, taylor_eval,
    Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [← mul_add, ← Nat.cast_add, eval_block_mul]
  ring

-- The iterated differences have unit denominators and integral polynomial numerators.
private lemma diff_eval (p : ℕ) [Fact p.Prime] (m x : ℕ) :
    (((fwdDiff (1 : ℕ))^[m]) (samples p)) x =
      samples p x * (numeratorAt p m x : ℚ_[p]) / denom p x m := by
  induction m generalizing x with
  | zero => simp [numeratorAt, numerator, denom]
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, samples_succ, eval_numerator_succ]
    push_cast
    have h₁ : (blockValue p (x + m) : ℚ_[p]) ≠ 0 :=
      norm_ne_zero_iff.mp (by simp [norm_blockValue])
    have hshift := denom_succ' p x m
    have hlast := denom_succ p x m
    calc
      _ = (-samples p x * (numeratorAt p m (x + 1) : ℚ_[p])) /
          denom p x (m + 1) - samples p x * (numeratorAt p m x : ℚ_[p]) / denom p x m := by
        rw [hshift]
        ring
      _ = _ := by
        rw [hlast]
        field_simp [denom_ne p x m, h₁]

private noncomputable def a (p : ℕ) [Fact p.Prime] (m : ℕ) : ℚ_[p] :=
  (((fwdDiff (1 : ℕ))^[m]) (samples p)) 0

private lemma norm_a (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖a p m‖ ≤ (p : ℝ) ^ (-(exponent m 0 : ℕ) : ℤ) := by
  rw [a, diff_eval, norm_div, norm_mul, norm_samples, denom_norm, one_mul, div_one,
    Padic.norm_int_le_pow_iff_dvd]
  simpa [numeratorAt, coeff_zero_eq_eval_zero] using dvd_numerator p m 0

private lemma factorial_ratio (p : ℕ) [Fact p.Prime] (l : ℕ) :
    (p : ℚ_[p]) ^ l * (l.factorial : ℚ_[p]) / ((p * l).factorial : ℚ_[p]) =
      (denom p 0 l)⁻¹ := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hf : (l.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  rw [factorial_blocks p l]
  push_cast
  rw [show (∏ i ∈ range l, (blockValue p i : ℚ_[p])) = denom p 0 l by simp [denom]]
  field_simp [hp, hf, denom_ne p 0 l]

private noncomputable def derivativeTerm (p : ℕ) [Fact p.Prime] (m : ℕ) : ℚ_[p] :=
  (-1) ^ m * a p (m + 1) / ((m + 1 : ℕ) : ℚ_[p])

private lemma derivativeTerm_eq (p : ℕ) [Fact p.Prime] (m : ℕ) :
    derivativeTerm p m = dworkTerm p m := by
  rw [derivativeTerm, dworkTerm, a, fwdDiff_iter_eq_sum_shift]
  simp only [factorial_ratio, nsmul_one, Nat.cast_id, zero_add, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_sum, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro l hl
  have h : l ≤ m + 1 := by have := mem_range.mp hl; omega
  have hs : (-1 : ℚ_[p]) ^ m * (-1) ^ (m + 1 - l) * (-1) ^ l = -1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, pow_succ, ← mul_assoc, ← pow_add]
    simp [← two_mul, pow_mul]
  unfold samples
  calc
    _ = ((-1 : ℚ_[p]) ^ m * (-1) ^ (m + 1 - l) * (-1) ^ l) *
        (((m + 1).choose l : ℕ) : ℚ_[p]) * (denom p 0 l)⁻¹ := by ring
    _ = _ := by rw [hs]; ring

private lemma norm_inv_nat_le (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ n := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn), ← zpow_neg, neg_neg,
    Padic.valuation_natCast, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p))

private noncomputable def rate (p : ℕ) : ℝ := (p : ℝ) ^ (-1 / 2 : ℝ)

private lemma rate_pos (p : ℕ) [Fact p.Prime] : 0 < rate p := by
  unfold rate
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

private lemma rate_lt_one (p : ℕ) [Fact p.Prime] : rate p < 1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)

private lemma norm_a_succ (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖a p (m + 1)‖ ≤ rate p ^ m := by
  apply (norm_a p (m + 1)).trans
  rw [rate, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_intCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
  rw [Int.cast_neg, Int.cast_natCast]
  have h : m ≤ 2 * exponent (m + 1) 0 := by unfold exponent; omega
  have hr : (m : ℝ) ≤ 2 * (exponent (m + 1) 0 : ℝ) := by exact_mod_cast h
  linarith

private noncomputable def bound (p : ℕ) (m : ℕ) : ℝ := (m + 1 : ℕ) * rate p ^ m

private lemma summable_bound (p : ℕ) [Fact p.Prime] : Summable (bound p) := by
  have hr : ‖rate p‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos (rate_pos p)] using rate_lt_one p
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one (k := 1) hr
  have h₀ := summable_geometric_of_norm_lt_one hr
  have hb : bound p = (fun m : ℕ ↦ ((m : ℝ) + 1) * rate p ^ m) := by
    funext m
    simp [bound]
  rw [hb]
  simpa only [pow_one, add_mul, one_mul] using h₁.add h₀

private lemma norm_derivativeTerm (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖derivativeTerm p m‖ ≤ bound p m := by
  rw [derivativeTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, bound, mul_comm]
  exact mul_le_mul (norm_inv_nat_le p _ (by omega)) (norm_a_succ p m)
    (norm_nonneg _) (by positivity)


private noncomputable def quotientTerm (p : ℕ) [Fact p.Prime] (l m : ℕ) : ℚ_[p] :=
  (mahler m ((l - 1 : ℕ) : ℤ_[p]) : ℚ_[p]) * a p (m + 1) / ((m + 1 : ℕ) : ℚ_[p])

private lemma norm_quotientTerm (p : ℕ) [Fact p.Prime] (l m : ℕ) :
    ‖quotientTerm p l m‖ ≤ bound p m := by
  rw [quotientTerm, div_eq_mul_inv, norm_mul, norm_mul, bound, mul_comm]
  refine mul_le_mul (norm_inv_nat_le p _ (by omega)) ?_ (by positivity) (by positivity)
  calc
    _ ≤ 1 * ‖a p (m + 1)‖ :=
      mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
    _ ≤ _ := by simpa using norm_a_succ p m

private lemma choose_quotient (p : ℕ) [Fact p.Prime] {l m : ℕ} (hm : m < l) :
    (((l - 1).choose m : ℕ) : ℚ_[p]) / ((m + 1 : ℕ) : ℚ_[p]) =
      ((l.choose (m + 1) : ℕ) : ℚ_[p]) / (l : ℚ_[p]) := by
  have h := Nat.choose_mul_succ_eq (l - 1) (l - 1 - m)
  have he : l - 1 + 1 = l := by omega
  rw [Nat.choose_symm (by omega : m ≤ l - 1), he,
    show l - (l - 1 - m) = m + 1 by omega,
    show l - 1 - m = l - (m + 1) by omega, Nat.choose_symm (by omega : m + 1 ≤ l)] at h
  have hl' : (l : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm' : ((m + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (div_eq_div_iff hm' hl').mpr (by exact_mod_cast h)

-- Newton interpolation at a positive integer gives a finite quotient expansion.
private lemma sum_quotientTerm (p : ℕ) [Fact p.Prime] {l : ℕ} (hl : 0 < l) :
    (∑' m, quotientTerm p l m) = (samples p l - samples p 0) / (l : ℚ_[p]) := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (samples p) l 0
  simp only [zero_add, nsmul_eq_mul, mul_one, Nat.cast_id] at h
  change samples p l = ∑ k ∈ range (l + 1), (l.choose k : ℚ_[p]) * a p k at h
  rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  have ha₀ : a p 0 = samples p 0 := rfl
  rw [h, ha₀, add_sub_cancel_right, Finset.sum_div, tsum_eq_sum (s := range l)]
  · apply sum_congr rfl
    intro m hm
    have hm' := mem_range.mp hm
    rw [quotientTerm, mahler_natCast_eq, PadicInt.coe_natCast]
    calc
      _ = a p (m + 1) * (((l - 1).choose m : ℚ_[p]) / ((m + 1 : ℕ) : ℚ_[p])) := by ring
      _ = _ := by rw [choose_quotient p hm']; ring
  · intro m hm
    have hlt : l - 1 < m := by
      have := not_lt.mp (mt mem_range.mpr hm)
      omega
    simp [quotientTerm, mahler_natCast_eq, Nat.choose_eq_zero_of_lt hlt]

private lemma cast_pow_sub_one (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((p ^ k - 1 : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ k - 1 := by
  rw [Nat.cast_sub (one_le_pow₀ (Fact.out : p.Prime).one_le), Nat.cast_pow, Nat.cast_one]

private lemma limit_quotientTerm (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Tendsto (fun k : ℕ ↦ quotientTerm p (p ^ k) m) atTop (𝓝 (derivativeTerm p m)) := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hz : Tendsto (fun k : ℕ ↦ ((p ^ k - 1 : ℕ) : ℤ_[p])) atTop (𝓝 (-1)) := by
    simp only [cast_pow_sub_one]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).sub
      (tendsto_const_nhds (x := (1 : ℤ_[p])))
  have ht : Tendsto (fun k : ℕ ↦ (mahler m ((p ^ k - 1 : ℕ) : ℤ_[p]) : ℚ_[p])) atTop
      (𝓝 ((mahler m (-1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((mahler m).continuous.continuousAt.tendsto.comp hz)
  have hv : (mahler m (-1 : ℤ_[p]) : ℚ_[p]) = (-1) ^ m := by
    have he : mahler m (-1 : ℤ_[p]) = (-1 : ℤ_[p]) ^ m := by
      rw [mahler_apply, Ring.choose_neg', Ring.multichoose_one,
        Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, mul_one]
    rw [he, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one]
  rw [hv] at ht
  exact (ht.mul_const _).div_const _

private lemma gamma_inverse_eq (p : ℕ) [Fact p.Prime] (l : ℕ)
    (h : Even l ∨ Odd p) : (gammaAtBlock p l)⁻¹ = -samples p l := by
  have hs : (-1 : ℚ_[p]) ^ (p * l) = (-1) ^ l := by
    rcases h with h | h
    · rw [(h.mul_left p).neg_one_pow, h.neg_one_pow]
    · rw [pow_mul, h.neg_one_pow]
  rw [gammaAtBlock, pow_add, pow_one, hs]
  simp only [samples, denom, zero_add, blockValue, Nat.cast_prod]
  have hi : ((-1 : ℚ_[p]) ^ l)⁻¹ = (-1) ^ l := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [mul_inv_rev, mul_inv_rev, hi, inv_neg, inv_one]
  ring


private theorem prove_identity : type_of% @OMA.S_mo_489870.main := by
  intro p hp
  have hsum : Summable (derivativeTerm p) :=
    (summable_bound p).of_norm_bounded (norm_derivativeTerm p)
  have hterms : derivativeTerm p = dworkTerm p := funext (derivativeTerm_eq p)
  rw [hterms] at hsum
  refine ⟨hsum, ?_⟩
  have hlim := tendsto_tsum_of_dominated_convergence (summable_bound p)
    (limit_quotientTerm p) (.of_forall fun k m ↦ norm_quotientTerm p (p ^ k) m)
  rw [hterms] at hlim
  apply (hlim.neg.div_const (p : ℚ_[p])).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hs : Even (p ^ k) ∨ Odd p := by
    rcases Nat.even_or_odd p with he | ho
    · exact Or.inl (he.pow_of_ne_zero (by omega))
    · exact Or.inr ho
  rw [sum_quotientTerm p (pow_pos hp.out.pos _), gamma_inverse_eq p _ hs,
    gamma_inverse_eq p 0 (Or.inl ⟨0, rfl⟩), Nat.cast_pow, pow_succ]
  ring

end OMA.S_mo_489870

theorem OMA.solution : type_of% @OMA.S_mo_489870.main :=
  OMA.S_mo_489870.prove_identity
