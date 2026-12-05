import OMAStatements.S_mo_251723
import Mathlib

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hM hdet
  have htrace : M.trace = 0 := by
    have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hM
    have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 1) hM
    have h₂ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hM
    have h₃ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 0) hM
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂ h₃
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.trace, Fin.sum_univ_two]
    by_contra hne
    have hb : M 0 1 = 0 := by
      apply (mul_eq_zero.mp (show (M 0 0 + M 1 1) * M 0 1 = 0 by linear_combination h₂)).resolve_left hne
    have hc : M 1 0 = 0 := by
      apply (mul_eq_zero.mp (show (M 0 0 + M 1 1) * M 1 0 = 0 by linear_combination h₃)).resolve_left hne
    rw [hb, hc] at h₀ h₁ hdet
    simp at h₀ h₁ hdet
    have ha : M 0 0 ≠ 0 := by
      intro hz
      simp [hz] at h₀
    apply hne
    apply (mul_eq_zero.mp (show M 0 0 * (M 0 0 + M 1 1) = 0 by linear_combination h₀ + hdet)).resolve_left ha
  have hpoly : M.charpoly = X ^ 2 - 1 := by rw [Matrix.charpoly_fin_two, htrace, hdet]; simp [sub_eq_add_neg]
  refine ⟨hpoly, ?_, ?_⟩
  all_goals
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two] at hdet htrace ⊢
    first | linear_combination hdet - htrace | linear_combination hdet + htrace
