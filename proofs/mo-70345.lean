import OMAStatements.S_mo_70345

open Finset OMA.S_mo_70345

theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  by_cases hn : n = 0
  · subst n
    simp [S, mean, Nat.Icc_eq_range']
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
  let I := Icc 1 n
  let m := mean x n
  let m' := mean x (n + 1)
  let z := x (n + 1)
  have hcard : I.card = n := by simp [I]
  have hsum : ∑ i ∈ I, x i = m * n := by
    change _ = ((∑ i ∈ I, x i) / (n : ℝ)) * n
    field_simp
  have hmean : m' = (m * n + z) / ((n : ℝ) + 1) := by
    change (∑ i ∈ Icc 1 (n + 1), x i) / ((n + 1 : ℕ) : ℝ) = _
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    push_cast
    exact congrArg (fun v : ℝ => (v + z) / ((n : ℝ) + 1)) hsum
  have hzero : ∑ i ∈ I, (x i - m) = 0 := by
    rw [sum_sub_distrib, hsum, sum_const, hcard, nsmul_eq_mul, mul_comm]
    ring
  have hshift : ∑ i ∈ I, (x i - m') ^ 2 =
      (∑ i ∈ I, (x i - m) ^ 2) + n * (m - m') ^ 2 := by
    have hterm (i : ℕ) :
        (x i - m') ^ 2 = (x i - m) ^ 2 + (2 * (m - m')) * (x i - m) + (m - m') ^ 2 := by ring
    simp only [hterm, sum_add_distrib, ← mul_sum, hzero, mul_zero, add_zero, sum_const,
      hcard, nsmul_eq_mul]
  change (∑ i ∈ Icc 1 (n + 1), (x i - m') ^ 2) =
    (∑ i ∈ I, (x i - m) ^ 2) + ((n : ℝ) / (n + 1)) * (z - m) ^ 2
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  change (∑ i ∈ I, (x i - m') ^ 2) + (z - m') ^ 2 = _
  rw [hshift, hmean]
  field_simp
  ring
