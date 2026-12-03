import OMAStatements.S_arxiv_2103_02115

open OMA.S_arxiv_2103_02115

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  let d := 4 * (n : ℝ) - (t : ℝ) ^ 2
  have hd : 1 ≤ d := by
    have hi : 1 ≤ 4 * (n : ℤ) - t ^ 2 := by omega
    change (1 : ℝ) ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2
    exact_mod_cast hi
  have hn : 0 < (n : ℝ) := by dsimp [d] at hd; nlinarith
  have hs : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (by linarith)
  let u := quadraticRoot t n 1
  let v := quadraticRoot t n (-1)
  have nu : ‖u‖ = Real.sqrt n := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    change (t / 2 : ℝ) * (t / 2) + (1 * Real.sqrt d / 2) * (1 * Real.sqrt d / 2) = n
    dsimp [d] at hs
    nlinarith
  have nv : ‖v‖ = Real.sqrt n := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    change (t / 2 : ℝ) * (t / 2) + (-1 * Real.sqrt d / 2) * (-1 * Real.sqrt d / 2) = n
    dsimp [d] at hs
    nlinarith
  have nuv : ‖u - v‖ = Real.sqrt d := by
    have h : u - v = ⟨0, Real.sqrt d⟩ := by
      apply Complex.ext
      · change (t / 2 : ℝ) - t / 2 = 0
        ring
      · change 1 * Real.sqrt d / 2 - -1 * Real.sqrt d / 2 = Real.sqrt d
        ring
    rw [h, Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (0 * 0 + Real.sqrt d * Real.sqrt d) = Real.sqrt d
    rw [zero_mul, zero_add, Real.mul_self_sqrt (by linarith)]
  have hden : 1 ≤ ‖u - v‖ := by rw [nuv, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd
  have hpow : (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) = (Real.sqrt (4 * (n : ℝ))) ^ (k - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one]
    congr 1
    ring
  rw [hpow]
  calc
    ‖traceFactor k t n‖ = ‖u ^ (k - 1) - v ^ (k - 1)‖ / ‖u - v‖ := norm_div _ _
    _ ≤ ‖u ^ (k - 1) - v ^ (k - 1)‖ := div_le_self (norm_nonneg _) hden
    _ ≤ 2 * (Real.sqrt n) ^ (k - 1) := by
      simpa [norm_pow, nu, nv, two_mul] using norm_sub_le (u ^ (k - 1)) (v ^ (k - 1))
    _ < 2 * (Real.sqrt (4 * (n : ℝ))) ^ (k - 1) := by
      have hlt : Real.sqrt (n : ℝ) < Real.sqrt (4 * (n : ℝ)) := Real.sqrt_lt_sqrt hn.le (by linarith)
      gcongr
      omega
