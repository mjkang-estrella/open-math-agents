import OMAStatements.S_mo_76496

theorem OMA.solution : type_of% @OMA.S_mo_76496.main :=
  Filter.exists_ultrafilter_iff.mpr inferInstance
