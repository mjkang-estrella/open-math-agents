import OMAStatements.S_arxiv_2210_09051

open Matrix OMA.S_arxiv_2210_09051

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  have ht (A : Mat) : (twist A).det = A.det + A 0 0 := by
    simp [twist,corner,det_fin_two]
    ring
  have hu (A : Mat) : (untwist A).det = A.det - A 0 0 := by
    simp [untwist,corner,det_fin_two]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A hA
    rcases hA with ⟨h00,h11,hd⟩
    exact ⟨by simpa [twist,corner] using h00,by norm_num [twist,corner,h11],by rw [ht,hd,h00]; norm_num⟩
  · intro A hA
    rcases hA with ⟨h00,h11,hd⟩
    exact ⟨by simpa [untwist,corner] using h00,by norm_num [untwist,corner,h11],by rw [hu,hd,h00]; norm_num⟩
  · intro A _
    simp [untwist,twist]
  · intro A _
    simp [untwist,twist]
  · intro b x h
    have hbx : b*x = -1 := by
      have hh := h.1
      simp [upper,lower,mul_apply,Fin.sum_univ_two] at hh
      linear_combination hh
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twist,corner,upper,lower,mul_apply,Fin.sum_univ_two,hbx] <;> try ring
    rw [mul_comm x b,hbx,neg_neg]
