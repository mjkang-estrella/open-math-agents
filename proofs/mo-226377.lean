import OMAStatements.S_mo_226377
import Mathlib

namespace OMA.X_mo_226377
open OMA.S_mo_226377

theorem mass_nonneg {n : ℕ} (rank : Order n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (out : Order n) :
    ∀ A : Tree n, 0 ≤ A.mass rank p out := by
  intro A
  induction A with
  | leaf r => simp only [Tree.mass]; split_ifs <;> norm_num
  | ask i j _ yes no ihy ihn =>
    simp only [Tree.mass]
    have h1 : 0 ≤ 1 - p := by linarith
    split_ifs <;> positivity

theorem mass_sum {n : ℕ} (rank : Order n) (p : ℝ) :
    ∀ A : Tree n, ∑ out, A.mass rank p out = 1 := by
  intro A
  induction A with
  | leaf r => simp [Tree.mass]
  | ask i j _ yes no ihy ihn =>
    simp only [Tree.mass]
    split_ifs
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ihy, ihn]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ihy, ihn]; ring

theorem mass_traverse {n : ℕ} (rank : Order n) (p : ℝ) (f : Order n → ℝ) :
    ∀ A : Tree n, ∑ out, A.mass rank p out * f out = OMA.S_mo_226377.Tree.traverse rank p f A := by
  intro A
  induction A with
  | leaf r => simp [Tree.mass, OMA.S_mo_226377.Tree.traverse]
  | ask i j _ yes no ihy ihn =>
    simp only [Tree.mass, OMA.S_mo_226377.Tree.traverse]
    split_ifs
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ihy, ihn]
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ihy, ihn]

theorem h01 : (0 : Fin 2) ≠ 1 := by decide

def sw : Order 2 := Equiv.swap 0 1

theorem univ_perm2 : (Finset.univ : Finset (Order 2)) = {1, sw} := by decide

theorem hne : (1 : Order 2) ≠ sw := by decide
theorem c1 : (1 : Order 2) 0 < (1 : Order 2) 1 := by decide
theorem c2 : ¬ (sw 0 < sw 1) := by decide
theorem hne' : sw ≠ 1 := by decide
theorem o11 : overlap 1 (1 : Order 2) 1 = 1 := by decide
theorem o1s : overlap 1 (1 : Order 2) sw = 0 := by decide
theorem os1 : overlap 1 sw (1 : Order 2) = 0 := by decide
theorem oss : overlap 1 sw sw = 1 := by decide
theorem card2 : (Fintype.card (Order 2) : ℝ) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]; norm_num

def tA : OMA.S_mo_226377.Tree 2 := .ask 0 1 h01 (.leaf 1) (.leaf sw)

def tB : OMA.S_mo_226377.Tree 2 :=
  .ask 0 1 h01 (.ask 0 1 h01 (.leaf 1) (.ask 0 1 h01 (.leaf 1) (.leaf sw)))
    (.ask 0 1 h01 (.ask 0 1 h01 (.leaf 1) (.leaf sw)) (.leaf sw))

theorem cA : Correct tA := by unfold Correct; decide
theorem cB : Correct tB := by unfold Correct; decide

end OMA.X_mo_226377

open OMA.X_mo_226377 OMA.S_mo_226377 in
theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  refine ⟨fun n m _ A _ p hp0 hp1 => ⟨fun rank => ⟨fun out => mass_nonneg rank p hp0 hp1 out A,
    mass_sum rank p A⟩, ?_⟩, ?_⟩
  · unfold expected
    congr 1
    exact Finset.sum_congr rfl (fun rank _ => mass_traverse rank p _ A)
  · refine ⟨tA, tB, cA, cB, fun p hp0 hp1 => ?_⟩
    have eA : expected tA 1 p = 1 - p := by
      simp only [expected, univ_perm2, Finset.sum_pair hne, tA, Tree.mass, c1, c2, if_true, if_false,
        hne, hne', o11, o1s, os1, oss, card2]
      push_cast; ring
    have eB : expected tB 1 p = 1 - 3 * p ^ 2 + 2 * p ^ 3 := by
      simp only [expected, univ_perm2, Finset.sum_pair hne, tB, Tree.mass, c1, c2, if_true, if_false,
        hne, hne', o11, o1s, os1, oss, card2]
      push_cast; ring
    refine ⟨eA, eB, ?_⟩
    rw [eA, eB]
    nlinarith [mul_pos (mul_pos hp0 (by linarith : (0:ℝ) < 1 - p)) (by linarith : (0:ℝ) < 1 - 2 * p)]
