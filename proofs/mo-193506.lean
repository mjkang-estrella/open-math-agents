import OMAStatements.S_mo_193506
import Mathlib

open Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_193506.main := by
  intro ι _ _ a K hK _
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hform (S : Finset ι) :
      (∑ i ∈ S, (a i : ℝ)) / ∏ i ∈ S, exp ((a i : ℝ) / K) =
        ((∑ i ∈ S, a i : ℕ) : ℝ) / exp ((((∑ i ∈ S, a i : ℕ)) : ℝ) / K) := by
    rw [← exp_sum, ← sum_div, Nat.cast_sum]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hform, hS, div_self hK₀.ne']
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hform] at hS
    let r : ℝ := ((∑ i ∈ S, a i : ℕ) : ℝ) / K
    have hl := (div_le_div_iff₀ (Real.exp_pos 1) (Real.exp_pos r)).mp hS
    have hl' : exp (r - 1) ≤ r := by
      rw [exp_sub]
      apply (div_le_iff₀ (exp_pos 1)).mpr
      apply (mul_le_mul_iff_right₀ hK₀).mp
      calc
        _ = (K : ℝ) * exp r := by ring
        _ ≤ _ := hl
        _ = _ := by dsimp [r]; field_simp
    by_contra hh
    have hne : r - 1 ≠ 0 := by
      intro he
      have hr : r = 1 := by linarith
      apply hh
      have hc := (div_eq_iff hK₀.ne').mp hr
      simp only [one_mul] at hc
      exact_mod_cast hc
    linarith [add_one_lt_exp hne]
