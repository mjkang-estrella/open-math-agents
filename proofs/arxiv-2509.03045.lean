import OMAStatements.S_arxiv_2509_03045

open scoped RealInnerProductSpace in
open OMA.S_arxiv_2509_03045 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03045.main := by
  intro d hd p q x y hp hq hx hy
  have he : ⟪p, q⟫ = ⟪q,p⟫ := real_inner_comm _ _
  have hh : ⟪x, transport q p y⟫ = ⟪transport p q x,y⟫ := by
    simp only [transport,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm x q, he]; ring
  refine ⟨hh,?_⟩
  rw [norm_sub_sq_real, real_inner_comm (transport p q x) y, ← hh]
  ring
