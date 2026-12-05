import OMAStatements.S_mo_52732

open MeasureTheory BoxIntegral OMA.S_mo_52732

theorem OMA.solution : type_of% @OMA.S_mo_52732.main := by
  intro f _ hf
  have hf' : IntegrableOn f (unitSquare : Set (Fin 2 → ℝ)) volume :=
    hf.mono_set unitSquare.coe_subset_Icc
  change HasIntegral unitSquare IntegrationParams.Henstock f BoxAdditiveMap.volume
    (∫ x in unitSquare.Icc, f x)
  rw [← setIntegral_congr_set unitSquare.coe_ae_eq_Icc]
  exact hf'.hasBoxIntegral IntegrationParams.Henstock rfl
