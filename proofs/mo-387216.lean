import OMAStatements.S_mo_387216
import Mathlib

open Matrix OMA.S_mo_387216
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  have xy : PX * PY = Complex.I • PZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [PX, PY, PZ, mul_apply, Fin.sum_univ_two]
  have yx : PY * PX = (-Complex.I) • PZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [PX, PY, PZ, mul_apply, Fin.sum_univ_two]
  have xz : PX * PZ = (-Complex.I) • PY := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [PX, PY, PZ, mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  have yz : PY * PZ = Complex.I • PX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [PX, PY, PZ, mul_apply, Fin.sum_univ_two]
  have xx : PX * PI = PX := by
    have h : PI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [PI, Matrix.one_apply]
    rw [h, mul_one]
  have yy : PY * PY = PI := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [PY, PI, mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  have zz : PZ * PZ = PI := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [PZ, PI, mul_apply, Fin.sum_univ_two]
  simp only [str3, ← mul_kronecker_mul, xy, yx, xz, yz, xx, yy, zz]
  constructor
  · ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
    simp [kronecker_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    ring_nf
    simp [Complex.I_sq]
  constructor <;> ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ <;>
    simp [kronecker_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq]
