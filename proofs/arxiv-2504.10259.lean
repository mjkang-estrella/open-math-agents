import OMAStatements.S_arxiv_2504_10259

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259.main := by
  intro p f s
  funext x
  unfold OMA.S_arxiv_2504_10259.blur
  have h := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun y : ℝ × ℝ => f (x - y) * p y) s
  rw [← h]
  congr 1
  funext y
  simp only
  congr 2
  abel
