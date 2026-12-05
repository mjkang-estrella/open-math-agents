import OMAStatements.S_mo_395813
import Mathlib

namespace OMA.X_mo_395813

open Metric

lemma nested {X : Type} [MetricSpace X] [ProperSpace X] (c : ℕ → X) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n) (hsub : ∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) :
    (⋂ n, closedBall (c n) (r n)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closedBall (c n) (r n)) hsub (fun n => ⟨c n, mem_closedBall_self (hr n)⟩)
    (isCompact_closedBall _ _) (fun _ => isClosed_closedBall)

/-- Dyadic lower approximations of √2. -/
noncomputable def c (n : ℕ) : ℚ := (⌊Real.sqrt 2 * 2 ^ n⌋ : ℚ) / 2 ^ n

lemma c_le (n : ℕ) : ((c n : ℚ) : ℝ) ≤ Real.sqrt 2 := by
  have h := Int.floor_le (Real.sqrt 2 * 2 ^ n)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  simp only [c]; push_cast
  rw [div_le_iff₀ hp]; exact h

lemma lt_c (n : ℕ) : Real.sqrt 2 < ((c n : ℚ) : ℝ) + 1 / 2 ^ n := by
  have h := Int.lt_floor_add_one (Real.sqrt 2 * 2 ^ n)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  simp only [c]; push_cast
  rw [← add_div, lt_div_iff₀ hp]; exact h

end OMA.X_mo_395813

open Metric OMA.X_mo_395813 in
theorem OMA.solution : type_of% @OMA.S_mo_395813.main := by
  refine ⟨fun c r hr hsub => nested c r hr hsub, fun c r hr hsub => nested c r hr hsub, ?_⟩
  intro h
  have hpow : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  obtain ⟨q, hq⟩ := h OMA.X_mo_395813.c (fun n => 2 / 2 ^ n) (fun n => by positivity) (fun n => by
    intro y hy
    rw [mem_closedBall, Rat.dist_eq] at hy ⊢
    have a1 := c_le n
    have a2 := lt_c n
    have a3 := c_le (n + 1)
    have a4 := lt_c (n + 1)
    have e : (2 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n := by rw [pow_succ]; field_simp
    rw [e] at hy
    have e2 : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 / 2 ^ n := by rw [pow_succ]; field_simp
    rw [e2] at a4
    have hp := hpow n
    rw [abs_le] at hy ⊢
    have : (2 : ℝ) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n := by ring
    have h12 : 1 / 2 / (2 : ℝ) ^ n ≤ 1 / 2 ^ n := by
      apply div_le_div_of_nonneg_right (by norm_num) hp.le
    constructor <;> linarith [hy.1, hy.2])
  rw [Set.mem_iInter] at hq
  have hbound : ∀ n : ℕ, |(q : ℝ) - Real.sqrt 2| ≤ 3 / 2 ^ n := by
    intro n
    have h1 := hq n
    rw [mem_closedBall, Rat.dist_eq] at h1
    have a1 := c_le n
    have a2 := lt_c n
    rw [abs_le] at h1 ⊢
    have : (3 : ℝ) / 2 ^ n = 2 / 2 ^ n + 1 / 2 ^ n := by ring
    constructor <;> linarith [h1.1, h1.2]
  have hzero : (q : ℝ) - Real.sqrt 2 = 0 := by
    by_contra hne
    have hpos : 0 < |(q : ℝ) - Real.sqrt 2| / 3 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have := hbound n
    have e : (3 : ℝ) / 2 ^ n = 3 * (1 / 2) ^ n := by rw [div_pow, one_pow]; ring
    rw [e] at this
    linarith
  exact irrational_sqrt_two.ne_rat q (by linarith)
