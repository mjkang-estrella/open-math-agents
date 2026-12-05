import OMAStatements.S_mo_90421

theorem OMA.solution : type_of% @OMA.S_mo_90421.main := by
  intro C _ premises conclusion hpt hprem
  unfold OMA.S_mo_90421.Equation.holds
  apply CategoryTheory.NatTrans.ext
  funext x
  have := hpt x (fun e he => by
    unfold OMA.S_mo_90421.Equation.atObj
    rw [hprem e he])
  exact this
