import OMAStatements.S_oeis_a035337

open Real OMA.S_oeis_a035337

theorem OMA.solution : type_of% @OMA.S_oeis_a035337.main := by
  intro n hn
  have hφ2 : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hφ1 : 1 < goldenRatio := one_lt_goldenRatio
  set m : ℤ := ⌊(n : ℝ) * goldenRatio⌋ with hm
  have hle : (m : ℝ) ≤ n * goldenRatio := Int.floor_le _
  have hlt : n * goldenRatio < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hne : (n : ℝ) * goldenRatio ≠ m :=
    (goldenRatio_irrational.natCast_mul (by omega : n ≠ 0)).ne_int m
  have hlt' : (m : ℝ) < n * goldenRatio := lt_of_le_of_ne hle (Ne.symm hne)
  have key : ⌊(m : ℝ) * goldenRatio⌋ = m + n - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have h : goldenRatio * ((m : ℝ) * goldenRatio - (m + n - 1)) = m - n * goldenRatio + goldenRatio := by
        linear_combination (m : ℝ) * hφ2
      nlinarith
    · have h : goldenRatio * ((m : ℝ) * goldenRatio - (m + n)) = m - n * goldenRatio := by
        linear_combination (m : ℝ) * hφ2
      nlinarith
  have k2 : ⌊(m : ℝ) * goldenRatio ^ 2⌋ = m + n - 1 + m := by
    rw [hφ2, mul_add, mul_one, Int.floor_add_intCast, key]
  have k3 : ⌊(n : ℝ) * goldenRatio ^ 2⌋ = m + n := by
    rw [hφ2, mul_add, mul_one, Int.floor_add_natCast]
  simp only [a, col1, col2, AA]
  rw [← hm, key, k2, k3]
  ring
