import OMAStatements.S_arxiv_2112_03567

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_03567.main := by
  intro β _ j k hj _
  rw [irrational_add_natCast_iff, mul_comm, irrational_mul_natCast_iff, and_iff_right hj.ne']
