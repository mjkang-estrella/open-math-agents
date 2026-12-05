import OMAStatements.S_arxiv_2603_26626

open OMA.S_arxiv_2603_26626

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c hn
  clear hn
  have h (x y : G) : gcomm (x * y) c = gconj x (gcomm y c) * gcomm x c := by
    unfold gcomm gconj
    group
  refine ⟨h _ _, ?_⟩
  induction n with
  | zero => simp [gcomm, gconj]
  | succ n ih =>
    rw [pow_succ, h, ih, List.range_succ, List.reverse_append, List.map_append, List.prod_append]
    simp
