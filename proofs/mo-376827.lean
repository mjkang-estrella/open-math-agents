import OMAStatements.S_mo_376827

namespace OMA.S_mo_376827

open Matrix LieAlgebra.SpecialLinear

private def thirdRowZero : Submodule ℂ Sl3 where
  carrier := {x | ∀ j, x.val 2 j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    change x.val 2 j + y.val 2 j = 0
    rw [hx j, hy j, add_zero]
  smul_mem' := by
    intro c x hx j
    change c * x.val 2 j = 0
    rw [hx j, mul_zero]

private theorem demazure_le_thirdRowZero : demazureModule ≤ thirdRowZero := by
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp [extremal]
  · intro x hx j
    change ∀ j, x.val 2 j = 0 at hx
    change (e1.val * x.val - x.val * e1.val) 2 j = 0
    fin_cases j <;> simp [e1, hx 0]
  · intro x hx j
    change ∀ j, x.val 2 j = 0 at hx
    change (e2.val * x.val - x.val * e2.val) 2 j = 0
    fin_cases j <;> simp [e2, hx 1]

private theorem relevantSubmodule_eq_bot :
    (demazureModule ⊓ ((ad h1).ker ⊓ (ad h2).ker) ⊓
      ((ad e1 ∘ₗ ad e1).ker ⊓ (ad e2).ker) : Submodule ℂ Sl3) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rcases hx with ⟨⟨hxD, hxH, _⟩, _, hxE⟩
  change ad h1 x = 0 at hxH
  change ad e2 x = 0 at hxE
  have hRow : ∀ j, x.val 2 j = 0 := demazure_le_thirdRowZero hxD
  have hCartan (i j : Fin 3) := congrArg (fun a : Sl3 => a.val i j) hxH
  simp only [ad, LieAlgebra.ad_apply, sl_bracket, h1, val_singleSubSingle,
    Matrix.sub_mul, Matrix.mul_sub,
    Submodule.coe_zero, Matrix.zero_apply] at hCartan
  have h01 := hCartan 0 1
  have h02 := hCartan 0 2
  have h10 := hCartan 1 0
  have h12 := hCartan 1 2
  simp at h01 h02 h10 h12
  have hx01 : x.val 0 1 = 0 := h01
  have hx02 : x.val 0 2 = 0 := h02
  have hx10 : x.val 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h10
  have hx12 : x.val 1 2 = 0 := h12
  have hRaising := congrArg (fun a : Sl3 => a.val 1 2) hxE
  change (e2.val * x.val - x.val * e2.val) 1 2 = 0 at hRaising
  have hx11 : x.val 1 1 = 0 := by simpa [e2, hRow 2] using hRaising
  have hTrace : Matrix.trace x.val = 0 := x.property
  have hx00 : x.val 0 0 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, hx11, hRow 2] using hTrace
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact hx00 | exact hx01 | exact hx02 | exact hx10 | exact hx11 |
      exact hx12 | exact hRow _

private theorem moduleMultiplicity_eq_zero : moduleMultiplicity = 0 := by
  simp [moduleMultiplicity, relevantSubmodule_eq_bot]

end OMA.S_mo_376827

open OMA.S_mo_376827 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_376827.main := by
  exact ⟨moduleMultiplicity_eq_zero, by decide⟩
