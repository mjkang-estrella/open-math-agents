import OMAStatements.S_mo_103196

namespace OMA.X_mo_103196

open Polynomial OMA.S_mo_103196

theorem two_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem w_sum {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k) :
    weight (∑ i, C (1 : ZMod 2) * X ^ k i) = n :=
  card_support_eq' k (fun _ => 1) hk (fun _ => one_ne_zero)

theorem wf (N : ℕ) (hN : 6 ≤ N) : weight (f N) = 5 := by
  have e : f N = ∑ i : Fin 5, C (1 : ZMod 2) * X ^ (![0, 1, 2, 3, N] i) := by
    simp [Fin.sum_univ_five, f]; ring
  rw [e, w_sum]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem wg (N : ℕ) (hN : 6 ≤ N) : weight (g N) = 6 := by
  have e : g N = ∑ i : Fin 6, C (1 : ZMod 2) * X ^ (![0, 1, 2, 3, 4, N] i) := by
    simp [Fin.sum_univ_six, g]; ring
  rw [e, w_sum]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem wf1 (N : ℕ) (hN : 6 ≤ N) : weight (f N * (X + 1)) = 4 := by
  have e : f N * (X + 1) = ∑ i : Fin 4, C (1 : ZMod 2) * X ^ (![0, 4, N, N + 1] i) := by
    simp only [Fin.sum_univ_four, f, map_one, one_mul]
    simp
    linear_combination (X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * two_zero
  rw [e, w_sum]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem wg1 (N : ℕ) (hN : 6 ≤ N) : weight (g N * (X + 1)) = 4 := by
  have e : g N * (X + 1) = ∑ i : Fin 4, C (1 : ZMod 2) * X ^ (![0, 5, N, N + 1] i) := by
    simp only [Fin.sum_univ_four, g, map_one, one_mul]
    simp
    linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * two_zero
  rw [e, w_sum]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

end OMA.X_mo_103196

open OMA.X_mo_103196 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h
    simp [Polynomial.coeff_one] at this
  · rw [wf N hN, wg N hN, wf1 N hN, wg1 N hN]
    norm_num
