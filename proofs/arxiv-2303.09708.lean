import OMAStatements.S_arxiv_2303_09708
import Mathlib

open OMA.S_arxiv_2303_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _
  have h : Commute (A n) (C * R) := by
    change A n * (C * R) = (C * R) * A n
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,C,R,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  refine ⟨h,?_⟩
  calc
    R * A n * R⁻¹ = C⁻¹ * ((C * R) * A n) * R⁻¹ := by group
    _ = C⁻¹ * A n * C := by rw [← h.eq]; group
