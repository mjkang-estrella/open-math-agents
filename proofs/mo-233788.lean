import OMAStatements.S_mo_233788

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := by
  intro X K _ _ _ _ ι hι f
  exact f.exists_restrict_eq hι.isOpen_range.isClosed_compl |>.imp fun F h =>
    fun ξ => congrArg (fun g : C(↥((Set.range ι)ᶜ), ℂ) => g ξ) h
