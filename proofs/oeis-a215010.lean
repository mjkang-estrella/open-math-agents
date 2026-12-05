import OMAStatements.S_oeis_a215010

/-!
Counterexample to the conjecture in OEIS A215010: the decagon with side lengths
`1, 4, 5, 8, 9, 2, 3, 6, 7, 10` (counterclockwise) has all interior angles equal, and its
side lengths are `1, 2, ..., 10` (`t = d = 1`) in some order.

With `ω = exp(2πi/10)` we have `ω^5 = -1`, so the closing sum `∑ s k * ω^k` equals
`∑_{k<5} (s k - s (k+5)) ω^k = -(1 - ω + ω^2 - ω^3 + ω^4)`, and
`(1 + ω)(1 - ω + ω^2 - ω^3 + ω^4) = 1 + ω^5 = 0` with `1 + ω ≠ 0` (its real part is
`1 + cos(π/5) > 0`).
-/

namespace OMA.X_oeis_a215010

open OMA.S_oeis_a215010

/-- The side lengths of the counterexample decagon, counterclockwise. -/
def s : Fin 10 → ℕ := ![1, 4, 5, 8, 9, 2, 3, 6, 7, 10]

/-- The positions `m` with `s k = 1 + m k`. -/
def m : Fin 10 → Fin 10 := ![0, 3, 4, 7, 8, 1, 2, 5, 6, 9]

/-- The inverse of `m`. -/
def mInv : Fin 10 → Fin 10 := ![0, 5, 6, 1, 2, 7, 8, 3, 4, 9]

/-- `m` as a permutation. -/
def σ : Equiv.Perm (Fin 10) where
  toFun := m
  invFun := mInv
  left_inv := by decide
  right_inv := by decide

theorem s_pos : ∀ k, 0 < s k := by decide

theorem s_ap : IsArithProgPerm 10 s :=
  ⟨1, 1, by norm_num, by norm_num, σ, by decide⟩

theorem closes : ClosesEquiangular 10 s := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 10) with hω
  have h5 : ω ^ 5 = -1 := by
    rw [hω, ← Complex.exp_nat_mul]
    have : (5 : ℕ) * (2 * Real.pi * Complex.I / 10) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hre : ω.re = Real.cos (Real.pi / 5) := by
    rw [hω]
    have : (2 * Real.pi * Complex.I / 10) = ((Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hpos : 0 < Real.cos (Real.pi / 5) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  have hne : 1 + ω ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hQ : 1 - ω + ω ^ 2 - ω ^ 3 + ω ^ 4 = 0 := by
    have : (1 + ω) * (1 - ω + ω ^ 2 - ω ^ 3 + ω ^ 4) = 0 := by
      have : (1 + ω) * (1 - ω + ω ^ 2 - ω ^ 3 + ω ^ 4) = 1 + ω ^ 5 := by ring
      rw [this, h5]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  have hk : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / ((10 : ℕ) : ℂ)) = ω ^ k := by
    intro k
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  unfold ClosesEquiangular
  simp only [hk]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, s, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  norm_num
  have e6 : ω ^ 6 = -ω := by rw [pow_succ, h5]; ring
  have e7 : ω ^ 7 = -ω ^ 2 := by rw [show 7 = 5 + 2 by rfl, pow_add, h5]; ring
  have e8 : ω ^ 8 = -ω ^ 3 := by rw [show 8 = 5 + 3 by rfl, pow_add, h5]; ring
  have e9 : ω ^ 9 = -ω ^ 4 := by rw [show 9 = 5 + 4 by rfl, pow_add, h5]; ring
  linear_combination (-1 : ℂ) * hQ + 2 * h5 + 3 * e6 + 6 * e7 + 7 * e8 + 10 * e9
end OMA.X_oeis_a215010

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215010.main) := by
  intro h
  have := h 10 OMA.X_oeis_a215010.s (by norm_num) OMA.X_oeis_a215010.s_pos
    OMA.X_oeis_a215010.closes OMA.X_oeis_a215010.s_ap
  norm_num at this
