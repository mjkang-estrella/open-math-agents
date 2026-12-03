import OMAStatements.S_mo_202096
import Mathlib

open OMA.S_mo_202096

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · have h : ∀ s : Fin 3 → Bool, (matrix s).det = 0 := by
        intro s
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
          norm_num [matrix, Matrix.det_fin_three, h0, h1, h2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
      exact h s
    · intro i
      simp [matrix]
  · intro s i j h
    unfold matrix
    simp only [if_neg h]
    split_ifs <;> norm_num
  · intro i j h
    let flip (s : Fin 3 → Bool) := Function.update s i (!s i)
    have hinv : Function.Involutive flip := by
      intro s
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne hj]
    let e := hinv.toPerm flip
    have hflip (s : Fin 3 → Bool) : matrix (e s) i j = -matrix s i j := by
      change matrix (flip s) i j = -matrix s i j
      simp only [matrix, if_neg h, flip, Function.update_self, Function.update_of_ne h.symm]
      cases s i <;> cases s j <;> norm_num
    have hsum : (∑ s : Fin 3 → Bool, matrix s i j) = ∑ s : Fin 3 → Bool, matrix (e s) i j :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum
    linarith
  · decide
