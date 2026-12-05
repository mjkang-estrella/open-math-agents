import OMAStatements.S_mo_291976

theorem OMA.solution : type_of% @OMA.S_mo_291976.main := by
  intro f g s ε hf hg hm hb hc hε
  exact MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf hg hm hb hc hε
