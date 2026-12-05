import OMAStatements.S_arxiv_2307_06069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069.main := by
  have hp : ∀ m : ℕ, (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m =
      !![1, 2 * (m : ℂ); 0, 1] := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Matrix.one_fin_two]
      simp
    | succ m ih =>
      rw [pow_succ, ih, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
  intro m
  rw [hp, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring
