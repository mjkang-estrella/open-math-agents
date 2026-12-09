import OMAStatements.S_mo_195475

/-! ## The two series with alternating denominator scales -/

namespace OMA.S_mo_195475

open scoped BigOperators
open Finset

private def denom : ℕ → ℕ
  | 0 => 1
  | j + 1 => 1024 * denom j ^ 5

private abbrev Q (j : ℕ) : ℝ := denom j

private theorem denom_pos (j : ℕ) : 0 < denom j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos (by decide) (pow_pos ih _)

private theorem Q_pos (j : ℕ) : 0 < Q j := by exact_mod_cast denom_pos j

private theorem Q_one_le (j : ℕ) : 1 ≤ Q j := by exact_mod_cast Nat.succ_le_of_lt (denom_pos j)

private theorem Q_step (j : ℕ) : Q (j + 1) = 1024 * Q j ^ 5 := by
  simp only [Q, denom, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem Q_twice (j : ℕ) : 2 * Q j ≤ Q (j + 1) := by
  have h : Q j ≤ Q j ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (Q_one_le j) (show 1 ≤ 5 by decide)
  rw [Q_step]
  linarith [Q_pos j]

private theorem Q_strictMono : StrictMono Q :=
  strictMono_nat_of_lt_succ fun j => (by linarith [Q_twice j, Q_pos j])

private theorem Q_large (j : ℕ) : (j : ℝ) + 1 ≤ Q j := by
  induction j with
  | zero => norm_num [Q, denom]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith [Q_twice j, Q_one_le j]

private theorem Q_doubling (j k : ℕ) : Q j * 2 ^ k ≤ Q (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ (2 : ℝ), ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (Q_twice (j + k))

private theorem denom_dvd {i j : ℕ} (h : i ≤ j) : denom i ∣ denom j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hj ih =>
    change denom i ∣ 1024 * denom j ^ 5
    exact ih.trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (5 : ℕ) ≠ 0)) _)

private noncomputable def term (a b : ℤ) (j : ℕ) : ℝ :=
  (if j % 2 = 0 then (a : ℝ) else (b : ℝ)) / Q j

private noncomputable def series (a b : ℤ) : ℝ := ∑' j : ℕ, term a b j

private noncomputable def partialSum (a b : ℤ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, term a b i

private theorem term_bound (a b : ℤ) {M : ℝ} (ha : |(a : ℝ)| ≤ M)
    (hb : |(b : ℝ)| ≤ M) (j : ℕ) : |term a b j| ≤ M / Q j := by
  rw [term, abs_div, abs_of_pos (Q_pos _)]
  exact div_le_div_of_nonneg_right (by split <;> assumption) (Q_pos _).le

private theorem term_summable (a b : ℤ) (j : ℕ) :
    Summable fun k : ℕ => term a b (j + k) := by
  let M := max |(a : ℝ)| |(b : ℝ)|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  refine ((summable_geometric_two).mul_left (M / Q j)).of_norm_bounded
    (f := fun k : ℕ => term a b (j + k)) fun k => ?_
  have hden : 0 < Q j * (2 : ℝ) ^ k := mul_pos (Q_pos j) (by positivity)
  rw [Real.norm_eq_abs, div_pow, one_pow]
  calc
    _ ≤ M / Q (j+k) := term_bound a b (le_max_left _ _) (le_max_right _ _) _
    _ ≤ M / (Q j * 2 ^ k) := div_le_div_of_nonneg_left hM hden (Q_doubling j k)
    _ = _ := by ring

private theorem series_eq (a b : ℤ) (j : ℕ) :
    series a b = partialSum a b j + ∑' k : ℕ, term a b (j + k) := by
  have h := term_summable a b 0
  simp only [zero_add] at h
  simpa only [series, partialSum, add_comm j] using (h.sum_add_tsum_nat_add j).symm

private theorem tail_bound (a b : ℤ) {M : ℝ} (ha : |(a : ℝ)| ≤ M)
    (hb : |(b : ℝ)| ≤ M) (j : ℕ) :
    |series a b - partialSum a b j| ≤ 2 * M / Q j := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  rw [series_eq a b j, add_sub_cancel_left]
  have hsum := ((summable_geometric_two).mul_left (M / Q j))
  have hnorm : Summable fun k : ℕ => |term a b (j + k)| := by
    simpa only [Real.norm_eq_abs] using (term_summable a b j).norm
  calc
    |∑' k : ℕ, term a b (j + k)| ≤ ∑' k : ℕ, |term a b (j + k)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hnorm :
          Summable fun k : ℕ => ‖term a b (j + k)‖))
    _ ≤ ∑' k : ℕ, (M / Q j) * ((1 : ℝ) / 2) ^ k := by
      refine hnorm.tsum_le_tsum (fun k => ?_) hsum
      rw [div_pow, one_pow]
      calc
        _ ≤ M / Q (j+k) := term_bound a b ha hb _
        _ ≤ M / (Q j * 2 ^ k) := div_le_div_of_nonneg_left hM (mul_pos (Q_pos j) (by positivity)) (Q_doubling j k)
        _ = _ := by ring
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; ring

private theorem partial_integer (a b : ℤ) (j : ℕ) :
    ∃ z : ℤ, Q j * partialSum a b (j + 1) = (z : ℝ) := by
  classical
  have ht (i : ℕ) (hi : i ∈ range (j + 1)) :
      ∃ z : ℤ, Q j * term a b i = (z : ℝ) := by
    obtain ⟨e, he⟩ := denom_dvd (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have hc : Q j = Q i * (e : ℝ) := by exact_mod_cast he
    let z : ℤ := (if i % 2 = 0 then a else b) * (e : ℤ)
    refine ⟨z, ?_⟩
    unfold z term
    rw [hc, Int.cast_mul, Int.cast_natCast]
    split_ifs <;> field_simp [(Q_pos i).ne'] <;> ring
  let f (i : ℕ) : ℤ := if h : i ∈ range (j+1) then (ht i h).choose else 0
  refine ⟨∑ i ∈ range (j+1), f i, ?_⟩
  rw [partialSum, mul_sum, Int.cast_sum]
  exact sum_congr rfl fun i hi => by simpa only [f, dif_pos hi] using (ht i hi).choose_spec

private theorem series_linear (a b : ℤ) :
    series a b = (a : ℝ) * series 1 0 + (b : ℝ) * series 0 1 := by
  have h1 := term_summable 1 0 0
  have h2 := term_summable 0 1 0
  simp only [zero_add] at h1 h2
  rw [series, series, series, ← tsum_mul_left, ← tsum_mul_left,
    ← (h1.mul_left _).tsum_add (h2.mul_left _)]
  congr 1
  funext j
  by_cases h : j % 2 = 0 <;> simp [term, h, div_eq_mul_inv]

end OMA.S_mo_195475

/-! ## Quadratic irrationality separates vectors outside the hyperplane -/

namespace OMA.S_mo_195475

open scoped BigOperators
open Finset

private theorem sqrt_two_separation (c z : ℤ) (hc : c ≠ 0) :
    (1 : ℝ) ≤ 4 * |(c : ℝ)| * |(c : ℝ) * Real.sqrt 2 - (z : ℝ)| := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hca : (1 : ℝ) ≤ |(c : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr hc
  have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr₀ : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr₂ : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  let e := |(c : ℝ) * Real.sqrt 2 - (z : ℝ)|
  change 1 ≤ 4 * |(c : ℝ)| * e
  by_cases he : 1 ≤ e
  · have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * |(c : ℝ)| by positivity)
    linarith
  have he' : e < 1 := lt_of_not_ge he
  have hne (d : ℤ) : (c : ℝ) * Real.sqrt 2 - (d : ℝ) ≠ 0 := by
    intro h
    apply irrational_sqrt_two.ne_rational d c
    exact (eq_div_iff hcR).2 (by linarith)
  have hnorm : (2 * c ^ 2 - z ^ 2 : ℤ) ≠ 0 := by
    intro h
    have hh : (2 : ℝ) * (c : ℝ)^2 - (z : ℝ)^2 = 0 := by exact_mod_cast h
    have hFac : ((c : ℝ) * Real.sqrt 2 - (z : ℝ)) *
        ((c : ℝ) * Real.sqrt 2 + (z : ℝ)) = 0 := by
      calc
        _ = (c : ℝ)^2 * (Real.sqrt 2)^2 - (z : ℝ)^2 := by ring
        _ = 0 := by rw [hr, mul_comm]; exact hh
    rcases mul_eq_zero.mp hFac with h' | h'
    · exact hne z h'
    · exact hne (-z) (by simpa using h')
  have hprod : (1 : ℝ) ≤ e * |(c : ℝ) * Real.sqrt 2 + (z : ℝ)| := by
    change 1 ≤ |(c : ℝ) * Real.sqrt 2 - (z : ℝ)| * _
    rw [← abs_mul]
    have hh : ((c : ℝ) * Real.sqrt 2 - (z : ℝ)) *
        ((c : ℝ) * Real.sqrt 2 + (z : ℝ)) = ((2 * c^2 - z^2 : ℤ) : ℝ) := by
      push_cast
      calc
        _ = (c : ℝ)^2 * (Real.sqrt 2)^2 - (z : ℝ)^2 := by ring
        _ = _ := by rw [hr]; ring
    rw [hh, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr hnorm
  have ht : |(c : ℝ) * Real.sqrt 2 + (z : ℝ)| ≤ 4 * |(c : ℝ)| := by
    calc
      _ = |2 * ((c : ℝ) * Real.sqrt 2) + (-((c : ℝ) * Real.sqrt 2 - (z : ℝ)))| := by
        congr 1
        ring
      _ ≤ |2 * ((c : ℝ) * Real.sqrt 2)| + e := by
        simpa only [abs_neg, e] using
          abs_add_le (2 * ((c : ℝ) * Real.sqrt 2)) (-((c : ℝ) * Real.sqrt 2 - (z : ℝ)))
      _ = 2 * (|(c : ℝ)| * Real.sqrt 2) + e := by
        rw [abs_mul, abs_mul (c : ℝ), abs_of_nonneg hr₀, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr₂ (abs_nonneg (c : ℝ))]
  exact hprod.trans (by simpa only [mul_comm e] using
    mul_le_mul_of_nonneg_left ht (show 0 ≤ e from abs_nonneg _))

private theorem small_error (j : ℕ) : 2 * Q j / Q (j + 1) ≤ 1 / (16 * Q j ^ 3) := by
  rw [div_le_div_iff₀ (Q_pos _) (mul_pos (by norm_num) (pow_pos (Q_pos _) _)), Q_step]
  have hp : Q j ^ 4 ≤ Q j ^ 5 := pow_le_pow_right₀ (Q_one_le _) (by decide)
  nlinarith only [hp, pow_nonneg (Q_pos j).le 4]

private noncomputable def value (a b c : ℤ) : ℝ :=
  series a b + (c : ℝ) * Real.sqrt 2

private theorem truncated_lower (a b c : ℤ) (hc : c ≠ 0) (j : ℕ)
    (hcb : |(c : ℝ)| ≤ Q j) (z : ℤ) :
    1 / (4 * Q j ^ 3) ≤ |partialSum a b (j + 1) + (c : ℝ) * Real.sqrt 2 - (z : ℝ)| := by
  let E := partialSum a b (j + 1) + (c : ℝ) * Real.sqrt 2 - (z : ℝ)
  obtain ⟨p, hp⟩ := partial_integer a b j
  let c' : ℤ := (denom j : ℤ) * c
  let z' : ℤ := (denom j : ℤ) * z - p
  have hc' : c' ≠ 0 := mul_ne_zero (by exact_mod_cast (denom_pos j).ne') hc
  have he : (c' : ℝ) * Real.sqrt 2 - (z' : ℝ) = Q j * E := by
    simp only [c', z', E, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    change Q j * (c : ℝ) * Real.sqrt 2 - (Q j * (z : ℝ) - (p : ℝ)) = _
    rw [mul_sub, mul_add, hp]
    ring
  have habs : |(c' : ℝ)| = Q j * |(c : ℝ)| := by
    simp only [c', Int.cast_mul, Int.cast_natCast, abs_mul]
    rw [abs_of_nonneg (Q_pos j).le]
  have hi := sqrt_two_separation c' z' hc'
  rw [he, abs_mul, abs_of_nonneg (Q_pos j).le, habs] at hi
  change 1 / (4 * Q j ^ 3) ≤ |E|
  apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos (Q_pos j) _))).2
  calc
    _ ≤ 4 * (Q j * |(c : ℝ)|) * (Q j * |E|) := hi
    _ ≤ 4 * (Q j * Q j) * (Q j * |E|) := by gcongr
    _ = _ := by ring

private theorem off_axis_lower (a b c : ℤ) (hc : c ≠ 0) (j : ℕ)
    (ha : |(a : ℝ)| ≤ Q j) (hb : |(b : ℝ)| ≤ Q j) (hcb : |(c : ℝ)| ≤ Q j) (z : ℤ) :
    1 / (8 * Q j ^ 3) ≤ |value a b c - (z : ℝ)| := by
  let E := value a b c - (z : ℝ)
  let S := series a b - partialSum a b (j + 1)
  have hS : |S| ≤ 1 / (16 * Q j ^ 3) := (tail_bound a b ha hb (j+1)).trans (small_error j)
  have hs : partialSum a b (j + 1) + (c : ℝ) * Real.sqrt 2 - (z : ℝ) = E - S := by
    simp only [E, S, value]
    ring
  have hlow := truncated_lower a b c hc j hcb z
  rw [hs] at hlow
  have hop : |E - S| ≤ |E| + |S| := by simpa using abs_sub_le E 0 S
  have hpow : 0 < Q j ^ 3 := pow_pos (Q_pos j) _
  have h₁ : 1 / (4 * Q j ^ 3) = 4 * (1 / (16 * Q j ^ 3)) := by ring
  have h₂ : 1 / (8 * Q j ^ 3) = 2 * (1 / (16 * Q j ^ 3)) := by ring
  rw [h₂]
  linarith [div_pos (by norm_num : (0 : ℝ) < 1) (mul_pos (by norm_num : (0 : ℝ) < 16) hpow)]

end OMA.S_mo_195475

/-! ## There are no rational linear relations between the coefficients and one -/

namespace OMA.S_mo_195475

open scoped BigOperators
open Finset

private theorem error_lt_inv (j : ℕ) : 1 / (16 * Q j ^ 3) < 1 / Q j := by
  apply one_div_lt_one_div_of_lt (Q_pos j)
  have hp : Q j ≤ Q j ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (Q_one_le _) (show 1 ≤ 3 by decide)
  linarith [Q_pos j]

private theorem abs_int_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr hz

private theorem series_not_int (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (z : ℤ) :
    series a b ≠ (z : ℝ) := by
  let M := max |(a : ℝ)| |(b : ℝ)|
  have hMa : |(a : ℝ)| ≤ M := le_max_left _ _
  have hMb : |(b : ℝ)| ≤ M := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt M
  let j := if a ≠ 0 then 2 * (n + 1) else 2 * (n + 1) + 1
  let k := j - 1
  have hj : k + 1 = j := by dsimp [k,j]; split_ifs <;> omega
  have hnk : n ≤ k := by dsimp [k,j]; split_ifs <;> omega
  have hMk : M ≤ Q k := by
    apply hn.le.trans
    exact (by exact_mod_cast hnk : (n : ℝ) ≤ k).trans (by linarith [Q_large k])
  have hMj : M ≤ Q j := hMk.trans (Q_strictMono.monotone (by omega))
  have hterm : 1 / Q j ≤ |term a b j| := by
    rw [term, abs_div, abs_of_pos (Q_pos j)]
    apply div_le_div_of_nonneg_right _ (Q_pos j).le
    by_cases ha : a ≠ 0
    · have hj' : j % 2 = 0 := by simp [j,ha]
      rw [if_pos hj']
      exact abs_int_ge_one ha
    · have hj' : j % 2 ≠ 0 := by dsimp only [j]; rw [if_neg ha]; omega
      rw [if_neg hj']
      exact abs_int_ge_one (hab.resolve_left ha)
  have ht₁ : |series a b - partialSum a b j| < 1 / Q k := by
    calc
      _ ≤ 2 * M / Q j := tail_bound a b hMa hMb j
      _ ≤ 2 * Q k / Q (k + 1) := by rw [hj]; gcongr
      _ ≤ _ := small_error k
      _ < _ := error_lt_inv k
  have ht₂ : |series a b - partialSum a b (j + 1)| < 1 / Q j := by
    calc
      _ ≤ 2 * M / Q (j + 1) := tail_bound a b hMa hMb (j+1)
      _ ≤ 2 * Q j / Q (j + 1) := by gcongr
      _ ≤ _ := small_error j
      _ < _ := error_lt_inv j
  have hnz : series a b - partialSum a b j ≠ 0 := by
    intro hz
    have hd : term a b j = -(series a b - partialSum a b (j + 1)) := by
      simp only [partialSum, sum_range_succ] at hz ⊢
      linarith
    rw [hd, abs_neg] at hterm
    exact (not_lt_of_ge hterm) ht₂
  obtain ⟨p, hp⟩ := partial_integer a b k
  rw [hj] at hp
  intro he
  let z' : ℤ := (denom k : ℤ) * z - p
  have hf : Q k * (series a b - partialSum a b j) = (z' : ℝ) := by
    simp only [z', Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_sub, Q] at *
    rw [he, hp]
  have hzp : z' ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hf
    exact (mul_ne_zero (Q_pos k).ne' hnz) hf
  have hsmall : |(z' : ℝ)| < 1 := by
    rw [← hf, abs_mul, abs_of_nonneg (Q_pos k).le]
    exact (mul_lt_mul_of_pos_left ht₁ (Q_pos k)).trans_eq (by field_simp [(Q_pos k).ne'])
  exact (not_lt_of_ge (abs_int_ge_one hzp)) hsmall

private theorem no_relation (a b c z : ℤ)
    (H : value a b c = (z : ℝ)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hc
    obtain ⟨n, hn⟩ := exists_nat_gt (max |(a : ℝ)| (max |(b : ℝ)| |(c : ℝ)|))
    have hB : max |(a : ℝ)| (max |(b : ℝ)| |(c : ℝ)|) ≤ Q n :=
      hn.le.trans (by linarith [Q_large n])
    have hb := (le_max_right |(a : ℝ)| _).trans hB
    have ht := off_axis_lower a b c hc n
      ((le_max_left _ _).trans hB) ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb) z
    rw [H, sub_self, abs_zero] at ht
    exact not_le_of_gt (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos (Q_pos n) _))) ht
  have hab : ¬ (a ≠ 0 ∨ b ≠ 0) := by
    intro hp
    apply series_not_int a b hp z
    simpa [value, hc] using H
  exact ⟨of_not_not (fun h => hab (Or.inl h)), of_not_not (fun h => hab (Or.inr h)), hc⟩

private noncomputable def coeffTuple : Fin 3 → ℝ := ![series 1 0, series 0 1, Real.sqrt 2]

private theorem coeffTuple_indep : LinearIndependent ℚ (Fin.cons (1 : ℝ) coeffTuple) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).1
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hs : value (f 1) (f 2) (f 3) = (-(f 0) : ℤ) := by
    rw [value, series_linear, Int.cast_neg]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_empty, Fin.cons_zero, Fin.cons_succ,
      coeffTuple, Matrix.cons_val_zero, Matrix.cons_val_succ, zsmul_eq_mul, mul_one, add_zero] at hf
    change (f 0 : ℝ) + ((f 1 : ℝ) * series 1 0 +
      ((f 2 : ℝ) * series 0 1 + (f 3 : ℝ) * Real.sqrt 2)) = 0 at hf
    linarith
  obtain ⟨ha, hb, hc⟩ := no_relation (f 1) (f 2) (f 3) (-(f 0)) hs
  have hz : f 0 = 0 := by
    have hh : (f 0 : ℝ) = 0 := by
      rw [ha, hb, hc] at hs
      have hz' : series 0 0 = 0 := by simp [series, term]
      simpa [value, hz'] using hs.symm
    exact_mod_cast hh
  intro i
  fin_cases i <;> assumption

end OMA.S_mo_195475

/-! ## At each scale a vector in the hyperplane beats every vector outside it -/

namespace OMA.S_mo_195475

open scoped BigOperators
open Finset

private theorem candidate_approx (a b : ℤ) (j : ℕ)
    (ha : |(a : ℝ)| ≤ 1) (hb : |(b : ℝ)| ≤ 1) (hz : term a b (j + 1) = 0) :
    ∃ z : ℤ, |Q j * series a b - (z : ℝ)| ≤ 1 / (16 * Q (j+1) ^ 3) := by
  have hp : partialSum a b (j + 2) = partialSum a b (j + 1) := by
    simp only [partialSum, show j + 2 = (j + 1) + 1 by omega, sum_range_succ, hz, add_zero]
  obtain ⟨z, hq⟩ := partial_integer a b j
  refine ⟨z, ?_⟩
  rw [← hq, ← hp, ← mul_sub, abs_mul, abs_of_nonneg (Q_pos j).le]
  calc
    _ ≤ Q j * (2 * 1 / Q (j + 2)) :=
      mul_le_mul_of_nonneg_left (tail_bound a b ha hb (j+2)) (Q_pos j).le
    _ ≤ 2 * Q (j+1) / Q (j+2) := by
      have hqj := Q_strictMono.monotone (Nat.le_succ j)
      rwa [mul_one, ← mul_div_assoc, mul_comm (Q j), div_le_div_iff_of_pos_right (Q_pos _),
        mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := small_error (j+1)

private theorem value_tuple (u : Fin 3 → ℤ) :
    (∑ i, coeffTuple i * (u i : ℝ)) = value (u 0) (u 1) (u 2) := by
  rw [value, series_linear, Fin.sum_univ_three]
  change series 1 0 * (u 0 : ℝ) + series 0 1 * (u 1 : ℝ) +
    Real.sqrt 2 * (u 2 : ℝ) = _
  ring

private theorem good_candidate (j : ℕ) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ sqLength v = Q j ^ 2 ∧
      integerDistance (∑ i, coeffTuple i * (v i : ℝ)) ≤ 1 / (16 * Q (j + 1) ^ 3) := by
  have qz : (denom j : ℤ) ≠ 0 := by exact_mod_cast (denom_pos j).ne'
  have hdist (x : ℝ) (z : ℤ) : integerDistance x ≤ |x - (z : ℝ)| := by
    apply ciInf_le
    exact ⟨0, by rintro _ ⟨i, rfl⟩; exact abs_nonneg _⟩
  by_cases hj : j % 2 = 0
  · let v : Fin 3 → ℤ := ![(denom j : ℤ),0,0]
    have hval : (∑ i, coeffTuple i * (v i : ℝ)) = Q j * series 1 0 := by
      rw [Fin.sum_univ_three]
      simp [coeffTuple, v, Q, mul_comm]
    have ht : term 1 0 (j+1) = 0 := by simp [term, show (j+1) % 2 ≠ 0 by omega]
    obtain ⟨z, hz⟩ := candidate_approx 1 0 j (by norm_num) (by norm_num) ht
    refine ⟨v, fun h => qz (congrFun h 0), ?_, ?_⟩
    · simp [sqLength, Fin.sum_univ_three, Q, v]
    · rw [hval]
      exact (hdist _ z).trans hz
  · let v : Fin 3 → ℤ := ![0,(denom j : ℤ),0]
    have hval : (∑ i, coeffTuple i * (v i : ℝ)) = Q j * series 0 1 := by
      rw [Fin.sum_univ_three]
      simp [coeffTuple, v, Q, mul_comm]
    have ht : term 0 1 (j+1) = 0 := by simp [term, show (j+1) % 2 = 0 by omega]
    obtain ⟨z, hz⟩ := candidate_approx 0 1 j (by norm_num) (by norm_num) ht
    refine ⟨v, fun h => qz (congrFun h 1), ?_, ?_⟩
    · simp [sqLength, Fin.sum_univ_three, Q, v]
    · rw [hval]
      exact (hdist _ z).trans hz

private theorem locate_scale (R : ℝ) (hR : 1 ≤ R) :
    ∃ j : ℕ, Q j ≤ R ∧ R < Q (j+1) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have h : ∃ i : ℕ, R < Q i := ⟨n, hn.trans_le (by linarith [Q_large n])⟩
  have hh := Nat.find_spec h
  cases hk : Nat.find h with
  | zero =>
    rw [hk] at hh
    have h₀ : Q 0 = 1 := by norm_num [Q,denom]
    rw [h₀] at hh
    exact (not_lt_of_ge hR hh).elim
  | succ j =>
    rw [hk] at hh
    refine ⟨j, le_of_not_gt ?_, hh⟩
    intro hj
    have hm := Nat.find_min' h hj
    omega

private theorem good_best_on_axis (u : Fin 3 → ℤ) (hu : best coeffTuple u) :
    u 2 = 0 := by
  by_contra hc
  let R := Real.sqrt (sqLength u)
  have huSq : 0 ≤ sqLength u := sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = sqLength u := Real.sq_sqrt huSq
  have hcoord (i : Fin 3) : |(u i : ℝ)| ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f := fun i => (u i : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hR : 1 ≤ R := (abs_int_ge_one hc).trans (hcoord 2)
  obtain ⟨j, hj, hj'⟩ := locate_scale R hR
  obtain ⟨v, hv, hvSq, hvVal⟩ := good_candidate j
  have hv_le : sqLength v ≤ sqLength u := by rw [hvSq, ← hR_sq]; exact pow_le_pow_left₀ (Q_pos _).le hj _
  have hbest := hu.2 v hv hv_le
  have hlow : 1 / (8 * Q (j+1) ^ 3) ≤ integerDistance (∑ i, coeffTuple i * (u i : ℝ)) := by
    rw [value_tuple, integerDistance]
    apply le_ciInf
    intro z
    exact off_axis_lower (u 0) (u 1) (u 2) hc (j+1) ((hcoord 0).trans hj'.le)
      ((hcoord 1).trans hj'.le) ((hcoord 2).trans hj'.le) z
  have hp : 0 < Q (j+1) ^ 3 := pow_pos (Q_pos _) _
  have hlt : 1 / (16 * Q (j+1) ^ 3) < 1 / (8 * Q (j+1) ^ 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact not_lt_of_ge (hlow.trans (hbest.trans hvVal)) hlt

end OMA.S_mo_195475

open OMA.S_mo_195475

theorem OMA.solution : type_of% @OMA.S_mo_195475.main := by
  refine ⟨2, coeffTuple, coeffTuple_indep, ?_⟩
  intro u hu
  exact good_best_on_axis u hu
