import OMAStatements.S_arxiv_2602_04034

open OMA.S_arxiv_2602_04034 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  classical
  intro A R B _ _ _ _ ops k h n
  obtain ⟨t,c,g,hg,hreg⟩ := h n
  refine ⟨t,c,g,hg,?_⟩
  intro f x
  have hcoef (y : Fin n → A) :
      (∑ i : Fin t, if g i x = y then c i else 0) = if x=y then 1 else 0 := by
    simpa only [smul_eq_mul, mul_ite, mul_one, mul_zero] using
      hreg (fun z => if z=y then (1:R) else 0) x
  calc
    _ = ∑ i : Fin t, ∑ y : Fin n → A, (if g i x = y then c i else 0) • f y := by
      apply sum_congr rfl
      intro i _
      simp [ite_smul, eq_comm]
    _ = ∑ y : Fin n → A, ∑ i : Fin t, (if g i x = y then c i else 0) • f y := sum_comm
    _ = ∑ y : Fin n → A, (if x=y then (1:R) else 0) • f y := by
      apply sum_congr rfl
      intro y _
      rw [← sum_smul,hcoef]
    _ = f x := by simp [ite_smul,eq_comm]
