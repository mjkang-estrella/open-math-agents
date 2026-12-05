import OMAStatements.S_mo_180758
import Mathlib

open Set Matrix
open OMA.S_mo_180758

namespace OMA.X_mo_180758

private theorem scale_form (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (x : Fin 2 → ℂ) :
    Form M (c • x) = Complex.normSq c * Form M x := by
  simp [Form, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply,
    Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]
  ring

private theorem dense_nonzero : Dense {x : Fin 2 → ℂ | ∀ i, x i ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y (i : Fin 2) : ℂ := if x i = 0 then ((ε/2 : ℝ) : ℂ) else x i
  have hhalf : 0 < ε / 2 := half_pos hε
  have hy : ∀ i, y i ≠ 0 := by
    intro i
    unfold y
    split
    · exact Complex.ofReal_ne_zero.mpr hhalf.ne'
    · assumption
  refine ⟨y, hy, ?_⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  by_cases hi : x i = 0
  · simp [y, hi, abs_of_pos hε]
    linarith
  · simp [y, hi, hε]

end OMA.X_mo_180758

open OMA.X_mo_180758 in
theorem OMA.solution : type_of% @OMA.S_mo_180758.main := by
  classical
  constructor
  · intro M _
    constructor
    · intro h
      have hone (x : Fin 2 → ℂ) (hx : ∀ i, x i ≠ 0) : 0 ≤ Form M x := by
        let z := x 1 / x 0
        let c := x 0 / z
        have hz : z ≠ 0 := div_ne_zero (hx 1) (hx 0)
        have hcx : c • (fun i : Fin 2 => z ^ ((i : ℕ) + 1)) = x := by
          ext i
          fin_cases i
          · change (x 0 / z) * z ^ 1 = x 0
            rw [pow_one, div_mul_cancel₀ _ hz]
          · change (x 0 / z) * z ^ 2 = x 1
            rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hz]
            dsimp [z]
            rw [mul_comm, div_mul_cancel₀ _ (hx 0)]
        rw [← hcx, scale_form]
        exact mul_nonneg (Complex.normSq_nonneg _) (h z)
      have hclosed : IsClosed {x : Fin 2 → ℂ | 0 ≤ Form M x} := by
        apply isClosed_le continuous_const
        unfold Form Matrix.mulVec dotProduct
        simp only [Fin.sum_univ_two, Pi.star_apply]
        fun_prop
      intro x
      exact closure_minimal hone hclosed (dense_nonzero x)
    · intro h z
      exact h _
  · let M : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,-1;0,2,0;-1,0,0]
    have h00 : M 0 0 = 0 := rfl
    have h01 : M 0 1 = 0 := rfl
    have h02 : M 0 2 = -1 := rfl
    have h10 : M 1 0 = 0 := rfl
    have h11 : M 1 1 = 2 := rfl
    have h12 : M 1 2 = 0 := rfl
    have h20 : M 2 0 = -1 := rfl
    have h21 : M 2 1 = 0 := rfl
    have h22 : M 2 2 = 0 := rfl
    have hform (x : Fin 3 → ℂ) :
        Form M x = (star (x 0) * (-x 2) + star (x 1) * (2*x 1) + star (x 2) * (-x 0)).re := by
      simp only [Form, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.star_apply,
        h00, h01, h02, h10, h11, h12, h20, h21, h22, zero_mul, neg_one_mul, zero_add, add_zero]
    refine ⟨M, ?_, ?_, ?_⟩
    · change M.conjTranspose = M
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M]
    · intro z
      have he :
          Form M (fun i : Fin 3 => z ^ ((i : ℕ) + 1)) =
            4 * z.im ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
        rw [hform]
        norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
        ring
      rw [he]
      positivity
    · intro h
      have hbad := h ![1,0,1]
      have hx : (![1,0,1] : Fin 3 → ℂ) 2 = 1 := rfl
      rw [hform] at hbad
      norm_num [hx, Complex.mul_re, Complex.mul_im] at hbad
