import OMAStatements.S_arxiv_2402_05108

open Matrix OMA.S_arxiv_2402_05108

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_05108.main := by
  intro τ υ _ _
  constructor
  · constructor
    · rintro ⟨s,h⟩
      have he := congrArg Matrix.det h
      simp only [rankThreeProduct,Matrix.det_mul,Matrix.det_one] at he
      norm_num [Matrix.det_fin_three,Matrix.cons_val_two] at he
      exact he
    · rintro rfl
      let s : Fin 10 → ℂ := ![1,-1,0,-1,0,-1,1,0,1,0]
      have h0 : s 0 = 1 := rfl
      have h1 : s 1 = -1 := rfl
      have h2 : s 2 = 0 := rfl
      have h3 : s 3 = -1 := rfl
      have h4 : s 4 = 0 := rfl
      have h5 : s 5 = -1 := rfl
      have h6 : s 6 = 1 := rfl
      have h7 : s 7 = 0 := rfl
      have h8 : s 8 = 1 := rfl
      have h9 : s 9 = 0 := rfl
      refine ⟨s,?_⟩
      simp only [rankThreeProduct,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [rankThreeProduct,Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  · constructor
    · rintro ⟨t,h⟩
      have he := congrArg Matrix.det h
      simp only [rankTwoProduct,Matrix.det_mul,Matrix.det_one] at he
      norm_num [Matrix.det_fin_two] at he
      exact he
    · rintro rfl
      let t : Fin 5 → ℂ := ![1,-1,1,0,0]
      have h0 : t 0 = 1 := rfl
      have h1 : t 1 = -1 := rfl
      have h2 : t 2 = 1 := rfl
      have h3 : t 3 = 0 := rfl
      have h4 : t 4 = 0 := rfl
      refine ⟨t,?_⟩
      simp only [rankTwoProduct,h0,h1,h2,h3,h4]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [rankTwoProduct,Matrix.mul_apply,Fin.sum_univ_two]
