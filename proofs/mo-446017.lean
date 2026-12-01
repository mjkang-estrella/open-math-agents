import OMAStatements.S_mo_446017

namespace OMA.X_mo_446017

open Filter
open scoped Topology

private noncomputable def b (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n + 2 => (K * b K t n + 2 * b K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))

private theorem b_pos {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) : 0 < b K t n := by
  induction n using Nat.twoStepInduction with
  | zero => change 0 < (1 : ℝ); norm_num
  | one => exact ht
  | more n ih₁ ih₂ =>
    change 0 < (K * b K t n + 2 * b K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))
    positivity

private theorem root_limit (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n, |a n| ≤ B ^ n / ((n + 1).factorial : ℝ)) :
    Tendsto (fun n : ℕ => |a n| ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := (FloorSemiring.tendsto_pow_div_factorial_atTop (B / ε)).eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hexp : 0 < ε ^ n := pow_pos hε _
  have hlt : B ^ n / (n.factorial : ℝ) < ε ^ n := by
    rw [div_pow, div_lt_iff₀ hfac, one_mul, div_lt_iff₀ hexp, mul_comm] at hn
    exact (div_lt_iff₀ hfac).2 hn
  have hlt' : |a n| < ε ^ n := calc
    _ ≤ B ^ n / ((n + 1).factorial : ℝ) := h n
    _ ≤ B ^ n / (n.factorial : ℝ) := by
      apply div_le_div_of_nonneg_left (pow_nonneg hB _) hfac
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    _ < _ := hlt
  have hr := Real.rpow_lt_rpow (abs_nonneg _) hlt' (inv_pos.mpr hnR)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, mul_inv_cancel₀ hnR.ne', Real.rpow_one] at hr
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hr

private theorem b_bound {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    b K t n ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ) := by
  let B := K + 2 * t + 2
  let q (j : ℕ) := b K t j * ((j + 1).factorial : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB₂ : K + B ≤ B ^ 2 := by
    have h1 : 2 ≤ B := by dsimp [B]; linarith
    have h2 : K ≤ B := by dsimp [B]; linarith
    nlinarith [mul_nonneg hB (sub_nonneg.mpr h1)]
  have qstep (j : ℕ) : q (j + 2) = K * q j + (2 / ((j : ℝ) + 2)) * q (j + 1) := by
    change ((K * b K t j + 2 * b K t (j + 1)) / (((j : ℝ) + 3) * (j + 2))) *
      ((j + 2 + 1).factorial : ℝ) =
      K * (b K t j * ((j + 1).factorial : ℝ)) +
      (2 / ((j : ℝ) + 2)) * (b K t (j + 1) * ((j + 1 + 1).factorial : ℝ))
    rw [Nat.factorial_succ (j + 2), Nat.factorial_succ (j + 1)]
    push_cast
    have h1 : (j : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hq : ∀ j, q j ≤ B ^ j := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => norm_num [q, b]
    | one =>
      norm_num [q, b, B]
      linarith
    | more j hj hj₁ =>
      have hle : (2 : ℝ) / (j + 2) ≤ 1 := by
        rw [div_le_iff₀ (by positivity), one_mul]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hq₁ : 0 ≤ q (j + 1) := mul_nonneg (b_pos hK ht _).le (by positivity)
      rw [qstep]
      calc
        _ ≤ K * B ^ j + 1 * B ^ (j + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hj hK)
            (mul_le_mul hle hj₁ hq₁ zero_le_one)
        _ = (K + B) * B ^ j := by rw [pow_succ]; ring
        _ ≤ B ^ 2 * B ^ j := mul_le_mul_of_nonneg_right hB₂ (pow_nonneg hB _)
        _ = B ^ (j + 2) := by rw [pow_add]; ring
  exact (le_div_iff₀ (by positivity)).2 (hq n)

end OMA.X_mo_446017

open OMA.X_mo_446017 in
theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  let a (n : ℕ) := (-1 : ℝ) ^ n * b K t n
  have hB : 0 ≤ K + 2 * t + 2 := by positivity
  have hsign (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hpositive (n : ℕ) : 0 < (-1 : ℝ) ^ n * a n := by
    simpa only [a, ← mul_assoc, hsign, one_mul] using b_pos hK ht n
  have habs (n : ℕ) : |a n| = b K t n := by
    simp [a, abs_mul, abs_pow, abs_of_pos (b_pos hK ht n)]
  have hbound (n : ℕ) : |a n| ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ) := by
    rw [habs]
    exact b_bound hK ht n
  refine ⟨a, by simp [a, b], by simp [a, b], ?_, hpositive, hbound,
    root_limit a _ hB hbound, ?_⟩
  · intro n
    have hrec : ((n : ℝ) + 3) * (n + 2) * b K t (n + 2) =
        K * b K t n + 2 * b K t (n + 1) := by
      change (((n : ℝ) + 3) * (n + 2)) *
        ((K * b K t n + 2 * b K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))) = _
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    simp only [a, pow_add]
    norm_num
    linear_combination ((-1 : ℝ) ^ n) * hrec
  · rw [habs, habs]
    norm_num [b, div_div]
