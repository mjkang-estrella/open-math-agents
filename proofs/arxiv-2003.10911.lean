import OMAStatements.S_arxiv_2003_10911

theorem OMA.X_arxiv_2003_10911.step (n q : ℕ) (h : 2 * (q + 1) ≤ n) :
    (n : ℝ) * Real.exp (-((2 * (q : ℝ) + 1) / n)) ≤ (n : ℝ) - q := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqn : (2 * (q : ℝ) + 2) ≤ n := by exact_mod_cast h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp ((2 * (q : ℝ) + 1) / n)
  have hnq : (0 : ℝ) ≤ n - q := by linarith
  calc (n : ℝ) ≤ (n - q) * ((2 * q + 1) / n + 1) := by
        rw [div_add_one hn.ne', mul_div_assoc', le_div_iff₀ hn]
        nlinarith
    _ ≤ (n - q) * Real.exp ((2 * q + 1) / n) := mul_le_mul_of_nonneg_left h1 hnq

theorem OMA.X_arxiv_2003_10911.mid (n : ℕ) : ∀ q : ℕ, 2 * q ≤ n →
    (n : ℝ) ^ q * Real.exp (-((q : ℝ) ^ 2 / n)) ≤ (n.descFactorial q : ℝ) := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro h
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ih' := ih (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
    have hexp : Real.exp (-(((q + 1 : ℕ) : ℝ) ^ 2 / n)) =
        Real.exp (-((q : ℝ) ^ 2 / n)) * Real.exp (-((2 * (q : ℝ) + 1) / n)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hexp]
    have hs := OMA.X_arxiv_2003_10911.step n q h
    calc (n : ℝ) ^ (q + 1) * (Real.exp (-((q : ℝ) ^ 2 / n)) * Real.exp (-((2 * (q : ℝ) + 1) / n)))
        = ((n : ℝ) ^ q * Real.exp (-((q : ℝ) ^ 2 / n))) *
            ((n : ℝ) * Real.exp (-((2 * (q : ℝ) + 1) / n))) := by ring
      _ ≤ (n.descFactorial q : ℝ) * ((n : ℝ) - q) :=
          mul_le_mul ih' hs (by positivity) (by positivity)
      _ = ((n : ℝ) - q) * (n.descFactorial q : ℝ) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q h
  refine ⟨?_, OMA.X_arxiv_2003_10911.mid n q h, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Real.add_one_le_exp (-((q : ℝ) ^ 2 / n))
    linarith
  · exact_mod_cast Nat.descFactorial_le_pow n q
