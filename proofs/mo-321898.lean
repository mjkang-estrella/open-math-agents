import OMAStatements.S_mo_321898

open OMA.S_mo_321898

theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro X op opInv hd _
  funext p
  obtain ⟨x, y, z⟩ := p
  simp only [oneT, T1, T, Function.comp_apply]
  rw [hd x y z]
