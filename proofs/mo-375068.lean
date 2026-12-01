import OMAStatements.S_mo_375068

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X Y tX tY hx hy
  obtain ⟨e⟩ := hx.2 Y tY hy.1
  obtain ⟨f⟩ := hy.2 X tX hx.1
  exact ⟨e.symm.trans ((Homeomorph.prodComm X Y).trans f)⟩
