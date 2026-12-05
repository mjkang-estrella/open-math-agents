import OMAStatements.S_mo_484024

theorem OMA.solution : type_of% @OMA.S_mo_484024.main := by
  intro ε hε
  refine ⟨cornersTheoremBound (ε / 3), ?_⟩
  intro n hn A hA hεA
  exact roth_3ap_theorem_nat ε hε hn A hA hεA
