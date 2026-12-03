import OMAStatements.S_mo_205953

open OMA.S_mo_205953
theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hm : StrictMono (fun n : ℕ => 2*n^3+1) := by
    intro i j h
    dsimp
    gcongr
  exact ⟨by simpa [values, Finset.card_image_of_injective _ hm.injective],
    fun n => hm.le_iff_le⟩
