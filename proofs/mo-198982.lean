import OMAStatements.S_mo_198982
import Mathlib

open OMA.S_mo_198982

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  have h (n : ℕ) : rule90^[n] single (n : ℤ) = true ∧
      ∀ i : ℤ, (n : ℤ) < i → rule90^[n] single i = false := by
    induction n with
    | zero =>
      refine ⟨by decide, fun i hi => ?_⟩
      simpa [single] using (ne_of_gt hi : i ≠ 0)
    | succ n ih =>
      constructor
      · rw [Function.iterate_succ_apply']
        change xor (rule90^[n] single ((n + 1 : ℕ) - 1 : ℤ))
          (rule90^[n] single ((n + 1 : ℕ) + 1 : ℤ)) = true
        rw [show ((n + 1 : ℕ) - 1 : ℤ) = n by omega, ih.1, ih.2 _ (by omega)]
        rfl
      · intro i hi
        rw [Function.iterate_succ_apply']
        change xor (rule90^[n] single (i - 1)) (rule90^[n] single (i + 1)) = false
        rw [ih.2 _ (by omega), ih.2 _ (by omega)]
        rfl
  intro n hn he
  have ht := (h n).1
  rw [he] at ht
  simp [single] at ht
  omega
