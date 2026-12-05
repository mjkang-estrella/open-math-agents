import OMAStatements.S_arxiv_1907_01594

open OMA.S_arxiv_1907_01594
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row ht hr
  constructor <;> funext ⟨i,j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      basisOperator, e0, e1, e2, e3, ht, hr, ← pow_two, Complex.I_sq] <;>
    ring_nf <;> simp [Complex.I_sq]
