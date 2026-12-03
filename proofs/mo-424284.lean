import OMAStatements.S_mo_424284

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have key : ∀ m : ZMod 3, ∑ n : ZMod 3, f (m + n) = ∑ n : ZMod 3, f n := fun m =>
    Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)
  simp_rw [← Finset.mul_sum, key, ← Finset.sum_mul, sq]
