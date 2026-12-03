import OMAStatements.S_arxiv_2401_04616

open OMA.S_arxiv_2401_04616

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  unfold rootMonomial y simpleRoot tildePsi
  norm_num [Finset.sum_add_distrib,Finset.sum_sub_distrib,two_nsmul]
  <;> abel
