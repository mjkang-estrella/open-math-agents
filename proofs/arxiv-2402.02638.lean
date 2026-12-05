import OMAStatements.S_arxiv_2402_02638
import Mathlib

open OMA.S_arxiv_2402_02638

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν _ _ _ M J Z hZ
  let A := Matrix (Fin m) (Fin m) ℂ
  let a : A := M.val
  let b : A := (M⁻¹).val
  have hab : a*b = 1 := M.val_inv
  have hba : b*a = 1 := M.inv_val
  let E : A ≃ₐ[ℂ] A :=
    { toFun := fun x => a*x*b
      invFun := fun x => b*x*a
      left_inv := by
        intro x
        calc
          b*(a*x*b)*a = (b*a)*x*(b*a) := by noncomm_ring
          _ = x := by simp [hba]
      right_inv := by
        intro x
        calc
          a*(b*x*a)*b = (a*b)*x*(a*b) := by noncomm_ring
          _ = x := by simp [hab]
      map_mul' := by
        intro x y
        calc
          a*(x*y)*b = a*x*(b*a)*y*b := by rw [hba,mul_one]; noncomm_ring
          _ = (a*x*b)*(a*y*b) := by noncomm_ring
      map_add' := by intro x y; simp [mul_add,add_mul]
      commutes' := by
        intro c
        rw [← Algebra.commutes c a,mul_assoc,hab,mul_one] }
  have he := E.toLinearEquiv.toContinuousLinearEquiv.map_tsum (L := SummationFilter.unconditional ℕ)
    (f := fun n : ℕ => (Complex.Gamma (↑((n : ℝ)*β+ν)))⁻¹ • J^n)
  change E (∑' n : ℕ, (Complex.Gamma (↑((n : ℝ)*β+ν)))⁻¹ • J^n) = _ at he
  have hF (n : ℕ) : E ((Complex.Gamma (↑((n : ℝ)*β+ν)))⁻¹ • J^n) =
      (Complex.Gamma (↑((n : ℝ)*β+ν)))⁻¹ • (E J)^n := by
    rw [map_smul,map_pow]
  rw [hZ]
  change (∑' n : ℕ, (Complex.Gamma (↑((n : ℝ)*β+ν)))⁻¹ • (E J)^n) =
    E (∑' n : ℕ, (Complex.Gamma (↑((n : ℝ)*β+ν)))⁻¹ • J^n)
  exact (tsum_congr hF).symm.trans he.symm
