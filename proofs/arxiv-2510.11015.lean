import OMAStatements.S_arxiv_2510_11015

open OMA.S_arxiv_2510_11015 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  generalize eventCount time hTime t = K
  induction K with
  | zero => simp [queueLength]
  | succ k ih =>
    rcases hk : event k with _ | i
    · simp only [queueLength, hk]
      omega
    · simp only [queueLength, hk]
      split_ifs <;> simp_all <;> omega
