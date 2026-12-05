import OMAStatements.S_mo_235052

open Matrix Finset OMA.S_mo_235052

namespace OMA.X_mo_235052

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem chains :
    (univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s)) =
      { ![(0,1), (0,2), (1,2)], ![(0,1), (1,2), (0,1)],
        ![(1,2), (0,1), (1,2)], ![(1,2), (0,2), (0,1)] } := by
  decide

private theorem expand (A : Matrix (Fin 3) (Fin 3) ℤ) :
    alpha 3 A =
      (A 0 0 - A 0 1) * (A 1 0 - A 1 2) * (A 2 1 - A 2 2) +
      (A 0 0 - A 0 1) * (A 1 1 - A 1 2) * (A 2 0 - A 2 1) +
      (A 0 1 - A 0 2) * (A 1 0 - A 1 1) * (A 2 1 - A 2 2) +
      (A 0 1 - A 0 2) * (A 1 0 - A 1 2) * (A 2 0 - A 2 1) := by
  unfold alpha
  change (∑ s ∈ univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s), _) = _
  rw [chains]
  rw [sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp [Fin.prod_univ_succ]
    ring
  all_goals decide

end OMA.X_mo_235052

open OMA.X_mo_235052

theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro A
  constructor
  · intro k l
    simp only [expand, Matrix.submatrix_apply, id_eq]
    fin_cases k <;> fin_cases l <;> simp [Equiv.swap_apply_def] <;> ring
  · intro i j hij
    simp only [expand, Matrix.submatrix_apply, id_eq]
    fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def] <;> ring
