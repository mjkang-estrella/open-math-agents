import OMAStatements.S_mo_448538

open Polynomial OMA.S_mo_448538

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨B, hB⟩
  let M := B 2
  let e : ℝ := (1 / 2) ^ M / 8
  let p : Polynomial ℝ := X ^ 2 - X + C (e + 1 / 4)
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e ≤ 1 / 8 := by
    dsimp [e]
    have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := M)
    linarith
  have hp (x : ℝ) : p.eval x = e + (x - 1 / 2) ^ 2 := by
    simp [p]
    ring
  have hd : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hb (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < p.eval x ∧ p.eval x < 1 := by
    rw [hp]
    constructor
    · positivity
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  obtain ⟨n, hn, b, hb', hrepr⟩ := hB p
    (fun x hx => ⟨(hb x hx.1 hx.2).1.le, (hb x hx.1 hx.2).2.le⟩)
    (fun x hx => hb x hx.1.le hx.2.le)
  have hnM : n ≤ M := by simpa [hd, M] using hn
  have hb0 : b 0 = e + 1 / 4 := by
    have h := congrArg (Polynomial.eval (0 : ℝ)) hrepr
    rw [hp] at h
    have hs : (∑ k : Fin (n + 1),
        (b k * (n.choose k.val : ℝ)) * (0 : ℝ) ^ k.val * (1 - 0) ^ (n - k.val)) = b 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro k _ hk
        have hval : k.val ≠ 0 := fun hval => hk (Fin.ext hval)
        simp [zero_pow hval]
      · simp
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one] at h
    rw [hs] at h
    linarith
  have h := congrArg (Polynomial.eval (1 / 2 : ℝ)) hrepr
  rw [hp] at h
  norm_num only [sub_self, zero_pow, Nat.succ_ne_zero, add_zero, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, eval_sub, eval_one] at h
  have hle := Finset.single_le_sum
    (f := fun k : Fin (n + 1) => (b k * (n.choose k.val : ℝ)) *
      (1 / 2 : ℝ) ^ k.val * (1 - 1 / 2) ^ (n - k.val))
    (fun k _ => by have := (hb' k).1; positivity)
    (Finset.mem_univ (0 : Fin (n + 1)))
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hh] at hle
  rw [← h] at hle
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    Nat.sub_zero, hb0] at hle
  have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnM
  have ht : 0 < (1 / 2 : ℝ) ^ M := by positivity
  dsimp [e] at *
  nlinarith [mul_nonneg he.le (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity)]
