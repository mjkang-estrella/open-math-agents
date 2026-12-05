import OMAStatements.S_mo_483445

open Complex OMA.S_mo_483445

theorem OMA.solution : type_of% @OMA.S_mo_483445.main := by
  intro h
  have hp (j : Fin 2) : (![3, 2] j).Prime ∧ 0 < (![2, 1] j) := by
    fin_cases j <;> decide
  have hi : Function.Injective (![3, 2] : Fin 2 → ℕ) := by decide
  have he := h 2 ![3, 2] ![2, 1] ![1, 0] 1 hp hi
  norm_num [Fin.sum_univ_two, Fin.prod_univ_two, localC, localD, primePower] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  let u : ℂ := 2 * Real.pi * I
  have hu : u ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hmul : (2 / 3 : ℂ) * u = (1 / 3 + (m : ℂ)) * u := by
    unfold u
    convert hm using 1 <;> ring
  have hh : ((2 / 3 : ℝ) : ℂ) = ((1 / 3 + (m : ℝ) : ℝ) : ℂ) := by
    push_cast
    exact mul_right_cancel₀ hu hmul
  have hre : (2 / 3 : ℝ) = 1 / 3 + (m : ℝ) := Complex.ofReal_injective hh
  have h₀ : (0 : ℝ) < m := by linarith
  have h₁ : (m : ℝ) < 1 := by linarith
  have h₀' : (0 : ℤ) < m := by exact_mod_cast h₀
  have h₁' : m < (1 : ℤ) := by exact_mod_cast h₁
  exact (not_lt_of_ge (Int.add_one_le_iff.mpr h₀')) h₁'
