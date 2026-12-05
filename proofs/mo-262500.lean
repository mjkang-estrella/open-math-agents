import OMAStatements.S_mo_262500
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hni
  let b (j : Fin q) := i j - 1
  let f (m : ℕ) := (m + 1).choose 2
  have hsuper (x y : ℕ) : f x + f y ≤ f (x + y) := by
    have he (z : ℕ) : (f z : ℚ) = ((z : ℚ) + 1) * z / 2 := by
      simp [f, Nat.cast_choose_two]
    have hh : (f x : ℚ) + f y ≤ f (x + y) := by
      simp only [he, Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) x) (Nat.cast_nonneg (α := ℚ) y)]
    exact_mod_cast hh
  have hs (s : Finset (Fin q)) : (∑ j ∈ s, f (b j)) ≤ f (∑ j ∈ s, b j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [sum_insert hj]
      exact (Nat.add_le_add_left ih _).trans (hsuper _ _)
  have badd (j : Fin q) : b j + 1 = i j := Nat.sub_add_cancel (hi j)
  have hsum : (∑ j, b j) + q = n := by
    simpa only [sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
      using (show (∑ j, (b j + 1)) = n by simpa only [badd] using hni)
  have hb : (∑ j, b j) = n - q := by omega
  simpa only [hb, f, badd] using hs univ
