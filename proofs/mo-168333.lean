import OMAStatements.S_mo_168333

open OMA.S_mo_168333

theorem OMA.solution : type_of% @OMA.S_mo_168333.main := by
  intro G H _ _ _ _ _ _ _ _ _ _
  let e := (TensorProduct.lift.equiv (RingHom.id ℤ) (Characters G) (Characters H)
    (AddCircle (1 : ℝ))).symm
  exact ⟨e.toAddEquiv, fun f g h => rfl⟩
