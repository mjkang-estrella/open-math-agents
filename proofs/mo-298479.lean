import OMAStatements.S_mo_298479

namespace OMA.X_mo_298479
open OMA.S_mo_298479

theorem expect_half {d n : ℕ} (f : (Fin n → Fin d) → ℝ) :
    expect n (fun _ => (1 / 2 : ℝ)) f = (1 / 2) ^ n * ∑ x, f x := by
  unfold expect
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]

theorem intL : (∑ x : Fin 2 → Fin 2, ∑ x' : Fin 2 → Fin 2, ∑ j : Fin 2,
    ((K1 x : ℤ) - (K1 (Function.update x j (x' j)) : ℤ)) ^ 2) = 64 := by
  decide

theorem natR : (∑ y : Fin 1 → Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
    ((if B y i = 0 ∧ 0 < B y j then 1 else 0) + (if B y j = 0 ∧ 0 < B y i then 1 else 0) : ℕ))
    = 4 := by
  decide

end OMA.X_mo_298479

open OMA.X_mo_298479 OMA.S_mo_298479 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro h
  have H := h 2 2 (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp) (by norm_num)
  simp only [expect_half] at H
  have hL : (∑ x : Fin 2 → Fin 2, ∑ x' : Fin 2 → Fin 2, ∑ j : Fin 2,
      ((K1 x : ℝ) - (K1 (Function.update x j (x' j)) : ℝ)) ^ 2) = 64 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) intL
    push_cast at this
    exact this
  have hR : (∑ y : Fin 1 → Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      ((if B y i = 0 ∧ 0 < B y j then (1 : ℝ) else 0) +
        (if B y j = 0 ∧ 0 < B y i then (1 : ℝ) else 0))) = 4 := by
    have := congrArg (fun t : ℕ => (t : ℝ)) natR
    push_cast at this
    exact this
  rw [← Finset.mul_sum] at H
  rw [hL] at H
  simp only [← Finset.mul_sum, mul_assoc] at H
  rw [hR] at H
  norm_num at H
