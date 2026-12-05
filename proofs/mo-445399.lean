import OMAStatements.S_mo_445399

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_445399.main := by
  intro a ξ
  rw [integral_dirac]
  refine ⟨rfl, ?_⟩
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I (-(ξ * a))
