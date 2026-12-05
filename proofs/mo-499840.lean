import OMAStatements.S_mo_499840
import Mathlib

open Matrix

private abbrev M (K : Type) := Matrix (Fin 4) (Fin 4) K
private abbrev A {K : Type} [Zero K] (a b c : K) : M K :=
  !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0]
private abbrev B {K : Type} [Zero K] (a b c : K) : M K :=
  !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]

set_option maxHeartbeats 1000000 in
private theorem realObstruction :
    ¬ ∃ P Q : M ℝ, P * Q = 1 ∧
      {N | ∃ a b c, N = P * A a b c * Q} = {N | ∃ a b c, N = B a b c} := by
  rintro ⟨P, Q, hPQ, h⟩
  have hQP : Q * P = 1 := (mul_eq_one_comm).1 hPQ
  let N := B (1 : ℝ) 0 0
  have hN : N ∈ {N | ∃ a b c, N = B a b c} := ⟨1, 0, 0, rfl⟩
  rw [← h] at hN
  obtain ⟨a, b, c, hN⟩ := hN
  have hnil : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hcon (X : M ℝ) : Q * (P * X * Q) * P = X := by
    rw [← mul_assoc Q, ← mul_assoc Q, hQP, one_mul, mul_assoc, hQP, mul_one]
  have hnilP : P * (A a b c * A a b c) * Q = 0 := by
    calc
      _ = (P * A a b c * Q) * (P * A a b c * Q) := by
        simp only [mul_assoc, ← mul_assoc Q P, hQP, one_mul]
      _ = _ := by rw [← hN, hnil]
  have hnilA : A a b c * A a b c = 0 := by
    rw [← hcon (A a b c * A a b c), hnilP, mul_zero, zero_mul]
  have hab := congrArg (fun m : M ℝ => m 0 3) hnilA
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hab
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rw [ha, hb] at hN
  have hentry (i j : Fin 4) : N i j = P i 0 * c * Q 3 j := by
    rw [hN]
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hminor : N 0 1 * N 2 3 = N 0 3 * N 2 1 := by
    simp only [hentry]
    ring
  norm_num [N, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hminor

private abbrev P : M ℂ :=
  !![1, 0, 0, 0; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 0, 0, 0, 2]
private noncomputable def Q : M ℂ :=
  !![1, 0, 0, 0; 0, 1/2, 1/2, 0; 0, -Complex.I/2, Complex.I/2, 0; 0, 0, 0, 1/2]

set_option maxHeartbeats 1000000 in
private theorem conjugate (a b c : ℂ) :
    P * A a b c * Q = B ((a - Complex.I * b) / 2) ((a + Complex.I * b) / 2) (c / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_499840.main := by
  refine ⟨realObstruction, P, Q, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.one_apply] <;>
      ring_nf <;> norm_num [Complex.I_sq] <;> decide
  · ext N
    constructor
    · rintro ⟨a, b, c, rfl⟩
      exact ⟨_, _, _, conjugate a b c⟩
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨a + b, Complex.I * (a - b), 2 * c, ?_⟩
      rw [conjugate]
      have h₁ : (a + b - Complex.I * (Complex.I * (a - b))) / 2 = a := by
        rw [← mul_assoc, Complex.I_mul_I]
        ring
      have h₂ : (a + b + Complex.I * (Complex.I * (a - b))) / 2 = b := by
        rw [← mul_assoc, Complex.I_mul_I]
        ring
      rw [h₁, h₂]
      have h₃ : 2 * c / 2 = c := by ring
      rw [h₃]
