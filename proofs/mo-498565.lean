import OMAStatements.S_mo_498565

theorem OMA.solution : type_of% @OMA.S_mo_498565.main := by
  intro n σ
  have h := card_derangements_eq_numDerangements (Fin n)
  rw [Fintype.card_fin] at h
  rw [← h]
  apply Fintype.card_congr
  refine (Equiv.mulLeft σ⁻¹).subtypeEquiv fun τ => ?_
  show (∀ i, τ i ≠ σ i) ↔ ∀ i, (σ⁻¹ * τ) i ≠ i
  refine forall_congr' fun i => not_congr ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, eq_comm]
