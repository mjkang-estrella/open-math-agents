import OMAStatements.S_mo_103880

noncomputable section

namespace DominantProof

open OMA.S_mo_103880 Finset Matrix
open scoped BigOperators Matrix

variable {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (h : IsUnit A.det)

include h

lemma from_inverse (dom : DiagonallyDominant A⁻¹) : DeletedRowTest A := by
  intro i
  let B := A⁻¹
  have prod (k : Fin n) : (∑ j ∈ univ.erase i, B i j*A j k)+B i i*A i k = (1 : Matrix (Fin n) (Fin n) 𝕜) i k := by
    rw [sum_erase_add _ _ (mem_univ i)]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M i k) (A.nonsing_inv_mul h)
  have hd := dom i
  change ∑ j ∈ univ.erase i, ‖B i j‖ ≤ ‖B i i‖ at hd
  have di : B i i ≠ 0 := by
    intro zero
    rw [zero,norm_zero] at hd
    have off (j) (hj : j ∈ univ.erase i) : B i j = 0 := norm_eq_zero.mp (le_antisymm
      ((single_le_sum (f := fun j => ‖B i j‖) (fun j _ => norm_nonneg _) hj).trans hd) (norm_nonneg _))
    have diag := prod i
    simp [zero,Finset.sum_eq_zero (fun j hj => by rw [off j hj,zero_mul] : ∀ j ∈ univ.erase i, B i j*A j i = 0)] at diag
  let w := fun j => -(B i i)⁻¹*B i j
  refine ⟨w,?_,?_⟩
  · simp only [w,norm_mul,norm_neg,norm_inv,← Finset.mul_sum]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr di)]
    simpa using hd
  · intro k hk
    have off := prod k
    rw [Matrix.one_apply_ne hk.symm] at off
    have val : ∑ j ∈ univ.erase i, B i j*A j k = -(B i i*A i k) := eq_neg_of_add_eq_zero_left off
    simp only [w,mul_assoc]
    rw [← Finset.mul_sum,val]
    simp [di]

lemma to_inverse (test : DeletedRowTest A) : DiagonallyDominant A⁻¹ := by
  intro i
  obtain ⟨w,hw,eqn⟩ := test i
  let v := fun j => if j=i then (1:𝕜) else -w j
  have vi : v i = 1 := by simp [v]
  have act (k : Fin n) : (v ᵥ* A) k = A i k - ∑ j ∈ univ.erase i, w j*A j k := by
    change ∑ j, v j*A j k = _
    rw [← sum_erase_add _ _ (mem_univ i),vi,one_mul]
    have off : ∑ j ∈ univ.erase i, v j*A j k = -∑ j ∈ univ.erase i, w j*A j k := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      simp [v,(mem_erase.mp hj).1]
    rw [off]
    ring
  let d := (v ᵥ* A) i
  have single : v ᵥ* A = Pi.single i d := by
    funext k
    by_cases hk : k=i
    · subst k; simp [d]
    · rw [act,eqn k hk,sub_self,Pi.single_eq_of_ne hk]
  have restore : v = d • A⁻¹ i := by
    have left := Matrix.vecMul_vecMul v A A⁻¹
    rw [A.mul_nonsing_inv h,Matrix.vecMul_one,single,Matrix.single_vecMul] at left
    exact left.symm
  have rd (j) : v j = d*A⁻¹ i j := congr_fun restore j
  have dn : d ≠ 0 := by
    intro dz
    have H := rd i
    simp [vi,dz] at H
  apply (le_of_mul_le_mul_left _ (norm_pos_iff.mpr dn))
  rw [mul_sum,← norm_mul,← rd,vi,norm_one]
  calc
    (∑ j ∈ univ.erase i, ‖d‖*‖A⁻¹ i j‖) = ∑ j ∈ univ.erase i, ‖w j‖ := by
      apply sum_congr rfl
      intro j hj
      rw [← norm_mul,← rd]
      simp [v,(mem_erase.mp hj).1]
    _ ≤ 1 := hw

end DominantProof

end

open DominantProof in
theorem OMA.solution : type_of% @OMA.S_mo_103880.main := by
  intro 𝕜 _ n A h
  exact ⟨from_inverse A h,to_inverse A h⟩
