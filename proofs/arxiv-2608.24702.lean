import OMAStatements.S_arxiv_2608_24702

open OMA.S_arxiv_2608_24702

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f _ x
  congr 1
  unfold hilbertSchmidtSq
  let e : (Fin (k+1) → Fin n) ≃ (Fin n) × (Fin k → Fin n) :=
    { toFun := fun j => (j 0, Fin.tail j)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro j
  rw [iteratedFDeriv_succ_apply_left]
  rfl
