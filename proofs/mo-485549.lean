import OMAStatements.S_mo_485549

namespace OMA.X_mo_485549

open OMA.S_mo_485549

lemma dig_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig; split_ifs <;> simp

lemma dig_le (j : ℕ) : (dig j : ℝ) ≤ 7 := by
  rcases dig_cases j with h | h <;> rw [h] <;> norm_num

lemma summ (m : ℕ) : Summable (fun j : ℕ => (dig (j + m) : ℝ) / 10 ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)).mul_left 7)
  rw [div_le_iff₀ (by positivity)]
  calc (dig (j + m) : ℝ) ≤ 7 := dig_le _
    _ = 7 * (1 / 10) ^ j * 10 ^ (j + 1) / 10 := by
        rw [pow_succ, show (7:ℝ) * (1 / 10) ^ j * (10 ^ j * 10) / 10 = 7 * ((1/10) ^ j * 10 ^ j) by ring,
          ← mul_pow]; norm_num
    _ ≤ 7 * (1 / 10) ^ j * 10 ^ (j + 1) := by
        have : (0:ℝ) ≤ 7 * (1 / 10) ^ j * 10 ^ (j + 1) := by positivity
        linarith

noncomputable def f (m : ℕ) : ℝ := ∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)

lemma f_succ (m : ℕ) : f m = dig m / 10 + f (m + 1) / 10 := by
  unfold f
  rw [(summ m).tsum_eq_zero_add, ← tsum_div_const]
  congr 1
  · simp
  · congr 1; funext j
    rw [show j + 1 + m = j + (m + 1) by ring, pow_succ]
    field_simp

lemma f_nonneg (m : ℕ) : 0 ≤ f m := tsum_nonneg (fun j => by positivity)

lemma f_lt_one (m : ℕ) : f m < 1 := by
  have hg : Summable (fun j : ℕ => (7:ℝ) / 10 * (1 / 10) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : f m ≤ ∑' j : ℕ, (7:ℝ) / 10 * (1 / 10) ^ j := by
    refine (summ m).tsum_le_tsum (fun j => ?_) hg
    rw [div_le_iff₀ (by positivity), pow_succ]
    have : (7:ℝ) / 10 * (1 / 10) ^ j * (10 ^ j * 10) = 7 := by
      rw [show (7:ℝ) / 10 * (1 / 10) ^ j * (10 ^ j * 10) = 7 * ((1/10) ^ j * 10 ^ j) by ring,
        ← mul_pow]; norm_num
    rw [this]; exact dig_le _
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith

lemma x_eq : x = f 0 := by
  unfold x f; simp

lemma int_part (m : ℕ) : ∃ a : ℕ, x * 10 ^ m = a + f m := by
  induction m with
  | zero => exact ⟨0, by simp [x_eq]⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨10 * a + dig m, ?_⟩
    have := f_succ m
    rw [pow_succ, ← mul_assoc, ha]
    push_cast
    linarith

lemma floor_eq (m : ℕ) : ∃ a : ℕ, ⌊x * 10 ^ (m + 1)⌋ = ((10 * a + dig m : ℕ) : ℤ) := by
  obtain ⟨a, ha⟩ := int_part m
  have h2 := f_succ m
  refine ⟨a, ?_⟩
  rw [Int.floor_eq_iff]
  have h0 := f_nonneg (m + 1)
  have h1 := f_lt_one (m + 1)
  rw [pow_succ, ← mul_assoc, ha]
  push_cast
  constructor <;> linarith

lemma digit_ne_one (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : digit (10 ^ n) x i ≠ 1 := by
  unfold digit
  obtain ⟨m, hm⟩ : ∃ m, n * (i + 1) = m + 1 := ⟨n * (i + 1) - 1, by
    have : 1 ≤ n * (i + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  have hpow : ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = (10 : ℝ) ^ (m + 1) := by
    rw [← hm]; push_cast; rw [pow_mul]
  rw [hpow]
  obtain ⟨a, ha⟩ := floor_eq m
  rw [ha, Int.toNat_natCast]
  intro h
  have h10 : (10 * a + dig m) % 10 ^ n % 10 = 1 % 10 := by rw [h]
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))] at h10
  rcases dig_cases m with hd | hd <;> rw [hd] at h10 <;> omega

end OMA.X_mo_485549

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn hnorm
  have hlt : 1 < 10 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have h := hnorm 1 ![1] (fun t => by fin_cases t; simpa using hlt)
  have hz : (fun N : ℕ => (((Finset.range N).filter fun i =>
      ∀ t : Fin 1, OMA.S_mo_485549.digit (10 ^ n) OMA.S_mo_485549.x (i + t) = ![1] t).card : ℝ) / N)
      = fun _ => 0 := by
    funext N
    rw [Finset.filter_false_of_mem]
    · simp
    · intro i _ hi
      have := hi 0
      simp at this
      exact OMA.X_mo_485549.digit_ne_one n hn i this
  rw [hz] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  have hpos : (0:ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith
