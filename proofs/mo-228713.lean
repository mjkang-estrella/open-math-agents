import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have hc : ∀ x : ZMod 5, x ≠ 0 → ∃ k : Fin 4, (2 : ZMod 5)^k.val = x := by decide
  obtain ⟨k,hk⟩ := hc x hx
  have he (n : ℕ) : f ((2 : ZMod 5)^n) = f 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hf, ih]
  rw [← hk, he]
