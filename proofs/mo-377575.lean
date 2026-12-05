import OMAStatements.S_mo_377575

open Matrix Complex
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_377575.main := by
  rintro ⟨Q, U, hQ, htri, he⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![2 * Complex.I, 1; 1, 0]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let B := A - D
  let N := U - D
  change A = Q * U * Q.transpose at he
  have hQt : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hU : Q.transpose * A * Q = U := by
    rw [he]
    calc
      _ = (Q.transpose * Q) * U * (Q.transpose * Q) := by noncomm_ring
      _ = U := by simp [hQt]
  have hAs : A.transpose = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hUs : U.transpose = U := by
    rw [← hU, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAs, Matrix.mul_assoc]
  have h10 : U 1 0 = 0 := htri 1 0 (by decide)
  have h01 : U 0 1 = 0 := by
    have hh := congrFun (congrFun hUs 1) 0
    exact hh.trans h10
  have hD : Q.transpose * D * Q = D := by
    simp [D, hQt]
  have hN : N = Q.transpose * B * Q := by
    simp only [N, B, Matrix.mul_sub, Matrix.sub_mul, hU, hD]
  have hB2 : B * B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, D, A, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, smul_eq_mul, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
  have hN2 : N * N = 0 := by
    rw [hN]
    calc
      _ = Q.transpose * B * (Q * Q.transpose) * B * Q := by noncomm_ring
      _ = Q.transpose * (B * B) * Q := by rw [hQ, mul_one]; noncomm_ring
      _ = 0 := by simp [hB2]
  have hN01 : N 0 1 = 0 := by simp [N, D, h01]
  have hN10 : N 1 0 = 0 := by simp [N, D, h10]
  have hN00 : N 0 0 = 0 := by
    have hh := congrFun (congrFun hN2 0) 0
    have hn : N 0 0 * N 0 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two, hN01] using hh
    exact mul_self_eq_zero.mp hn
  have hN11 : N 1 1 = 0 := by
    have hh := congrFun (congrFun hN2 1) 1
    have hn : N 1 1 * N 1 1 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two, hN10] using hh
    exact mul_self_eq_zero.mp hn
  have hNz : N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN00, hN01, hN10, hN11]
  have hUD : U = D := sub_eq_zero.mp hNz
  rw [hUD] at he
  have hright : Q * D * Q.transpose = D := by
    simp [D, hQ]
  rw [hright] at he
  have hh := congrFun (congrFun he 0) 1
  norm_num [A, D, Matrix.one_apply] at hh
