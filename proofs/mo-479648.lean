import OMAStatements.S_mo_479648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479648.main := by
  classical
  constructor
  · intro W _ V hmono
    constructor
    · intro h w
      by_cases hw : V w
      · exact Or.inl hw
      · exact Or.inr fun v hv hV => hw ((h w v hv).mpr hV)
    · intro h u v huv
      refine ⟨hmono u v huv, fun hv => ?_⟩
      rcases h u with hu | hu
      · exact hu
      · exact False.elim (hu v huv hv)
  · refine ⟨ℕ, inferInstance, fun w => (1 : ℕ) ≤ w, ?_, 0, ?_⟩
    · exact fun _ _ h₁ h₂ => h₂.trans h₁
    · rintro (h | h)
      · exact (show ¬ (1 : ℕ) ≤ 0 by decide) h
      · exact h 1 (by decide) le_rfl
