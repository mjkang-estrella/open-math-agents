import OMAStatements.S_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  constructor
  · intro h
    ext i j
    have hh := congrFun (congrFun (h (1/2)) i) j
    have h₁ := congrFun (congrFun hAB i) j
    have h₂ := congrFun (congrFun hCD i) j
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hh h₁ h₂ ⊢
    linear_combination 4*hh-h₁-h₂
  · intro h t
    ext i j
    have hh := congrFun (congrFun h i) j
    have h₁ := congrFun (congrFun hAB i) j
    have h₂ := congrFun (congrFun hCD i) j
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hh h₁ h₂ ⊢
    linear_combination (1-t)^2*h₁+t^2*h₂+t*(1-t)*hh
