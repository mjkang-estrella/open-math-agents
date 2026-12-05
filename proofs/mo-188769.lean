import OMAStatements.S_mo_188769

open Matrix OMA.S_mo_188769

namespace OMA.X_mo_188769

private def swapBlock (R : Type) [Ring R] : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R :=
  fromBlocks 0 1 (-1) 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem swap_det_int : (swapBlock ℤ).det = 1 := by decide +kernel

private theorem swap_det : (swapBlock ℂ).det = 1 := by
  have he : (swapBlock ℤ).map (Int.castRingHom ℂ) = swapBlock ℂ := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [swapBlock, Matrix.map_apply, Matrix.one_apply]
  rw [← he]
  change ((Int.castRingHom ℂ).mapMatrix (swapBlock ℤ)).det = 1
  rw [← RingHom.map_det, swap_det_int, map_one]

private theorem swap_conj : swapBlock ℂ * drho D1 = drho D2 * swapBlock ℂ := by
  have h12 : D2 = -D1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D1,D2,diagonal_apply]
  have hT : D1ᵀ = D1 := by simp [D1]
  simp [drho, swapBlock, fromBlocks_multiply, h12,hT]

end OMA.X_mo_188769

open OMA.X_mo_188769 in
theorem OMA.solution : type_of% @OMA.S_mo_188769.main := by
  constructor
  · let a : SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ := ⟨swapBlock ℂ, swap_det⟩
    refine ⟨a,?_⟩
    have ha : (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) *
        ((a⁻¹ : SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) : Matrix _ _ ℂ) = 1 := by
      exact congrArg (fun g : SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ =>
        (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)) (mul_inv_cancel a)
    change swapBlock ℂ * drho D1 * _ = drho D2
    rw [swap_conj, Matrix.mul_assoc, ← show (a : Matrix _ _ ℂ) = swapBlock ℂ from rfl, ha,
      Matrix.mul_one]
  · rintro ⟨b,hb⟩
    have h := congrArg (fun M => M.toBlocks₁₁) hb
    simp only [rho,drho,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
      zero_add,toBlocks_fromBlocks₁₁] at h
    have hdet := congrArg Matrix.det h
    have hb₁ : ((b : Matrix (Fin 3) (Fin 3) ℂ)).det = 1 := b.property
    have hb₂ : ((b⁻¹ : SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ).det = 1 :=
      (b⁻¹).property
    rw [Matrix.det_mul, Matrix.det_mul, hb₁, hb₂, one_mul, mul_one] at hdet
    simp only [D1,D2, det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hdet
    norm_num at hdet
