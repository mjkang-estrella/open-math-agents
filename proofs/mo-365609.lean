import OMAStatements.S_mo_365609

namespace OMA.X_mo_365609
open OMA.S_mo_365609

def xs : Fin 4 → ℕ := ![0, 10, 5, 9]

def Wt (i j : Fin 4) : ℕ := 10 - ((xs i : ℤ) - xs j).natAbs

noncomputable def pts (i : Fin 4) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((xs i : ℝ) / 10)

lemma hd (i j : Fin 4) : dist (pts i) (pts j) = 1 - (Wt i j : ℝ) / 10 := by
  simp only [pts, PiLp.dist_single_same]
  fin_cases i <;> fin_cases j <;> norm_num [Wt, xs, Real.dist_eq, abs_of_nonneg, abs_of_nonpos]

def T (q : Equiv.Perm (Fin 4)) : ℕ := tripleScore Wt q

lemma hscore (q : Equiv.Perm (Fin 4)) : score pts q = (T q : ℝ) / 10 := by
  simp only [score, T, tripleScore, hd, sub_sub_cancel, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Finset.sum_div, ite_div, zero_div]

lemma hmax : ∀ q : Equiv.Perm (Fin 4), T q ≤ T (Equiv.swap 0 3) := by decide

lemma hs21 : ∑ q ∈ preceding (2 : Fin 4) 1, T q = 218 := by decide
lemma hs12 : ∑ q ∈ preceding (1 : Fin 4) 2, T q = 198 := by decide
lemma hc21 : (preceding (2 : Fin 4) 1).card = 12 := by decide
lemma hc12 : (preceding (1 : Fin 4) 2).card = 12 := by decide

lemma hmean (i j : Fin 4) : meanBefore (score pts) i j =
    ((∑ q ∈ preceding i j, T q : ℕ) : ℝ) / 10 / ((preceding i j).card : ℝ) := by
  simp only [meanBefore, hscore, Nat.cast_sum, Finset.sum_div]

end OMA.X_mo_365609

open OMA.X_mo_365609 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609.main) := by
  intro h
  have key := h 1 4 pts
    (by
      intro i j hij
      have e := hd i j
      rw [hij, dist_self] at e
      fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [Wt, xs] at e))
    (by intro i j; rw [hd]; have : (0 : ℝ) ≤ Wt i j := Nat.cast_nonneg _; linarith)
    ⟨0, 1, by rw [hd]; norm_num [Wt, xs]⟩
    (Equiv.swap 0 3)
    (by intro q; rw [hscore, hscore]; have := hmax q; gcongr)
    1 2 (by decide)
  rw [hmean, hmean, hs21, hs12, hc21, hc12] at key
  norm_num at key
