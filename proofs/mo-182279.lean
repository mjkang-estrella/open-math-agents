import OMAStatements.S_mo_182279

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_182279.main := by
  intro V _ _ _ Ω _ μ L h
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq V
  have hall : ∀ᵐ t ∂μ, ∀ n, L t (u n) = 0 := ae_all_iff.2 (fun n => h (u n))
  filter_upwards [hall] with t ht v
  exact hu.induction_on (p := fun w => L t w = 0) v
    (isClosed_eq (L t).continuous continuous_const) ht
