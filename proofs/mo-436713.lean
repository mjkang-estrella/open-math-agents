import OMAStatements.S_mo_436713

open Matrix Finset
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  constructor
  · intro m n A P hA w
    let B (i : Fin m) := (P : Matrix (Fin n) (Fin n) ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)
    have hdiag (M N : Matrix (Fin n) (Fin n) ℝ)
        (hM : M.BlockTriangular id) (hN : N.BlockTriangular id) (i : Fin n) :
        (M * N) i i = M i i * N i i := by
      rw [Matrix.mul_apply, sum_eq_single i]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · rw [hM h, zero_mul]
        · rw [hN h, mul_zero]
      · simp
    have hw (w : List (Fin m)) :
        (w.map B).prod.BlockTriangular id ∧ ∀ j, 0 ≤ (w.map B).prod j j := by
      induction w with
      | nil => exact ⟨blockTriangular_one, by simp⟩
      | cons i w ih =>
        refine ⟨(hA i).1.mul ih.1, fun j => ?_⟩
        change 0 ≤ (B i * (w.map B).prod) j j
        rw [hdiag _ _ (hA i).1 ih.1]
        exact mul_nonneg ((hA i).2 j) (ih.2 j)
    have he (w : List (Fin m)) : (w.map B).prod =
      (P : Matrix (Fin n) (Fin n) ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, ih, B]
        calc
          _ = (↑P * A i) * ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * ↑P) *
                (w.map A).prod * ↑(P⁻¹) := by simp only [mul_assoc]
          _ = _ := by rw [Units.inv_mul, mul_one, mul_assoc (↑P) (A i)]
    rw [← trace_units_conj P ((w.map A).prod), ← he]
    exact sum_nonneg fun j _ => (hw w).2 j
  · intro m n A w
    dsimp only
    have he (w : List (Fin m)) :
        (w.map fun i => A i ⊗ₖ (A i).map (starRingEnd ℂ)).prod =
          (w.map A).prod ⊗ₖ (w.map A).prod.map (starRingEnd ℂ) := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, ih, Matrix.map_mul, mul_kronecker_mul]
    change let z := ((w.map fun i => A i ⊗ₖ (A i).map (starRingEnd ℂ)).prod).trace
           z.im = 0 ∧ 0 ≤ z.re
    dsimp only
    rw [he, trace_kronecker, ← AddMonoidHom.map_trace (starRingEnd ℂ)]
    rw [Complex.mul_conj]
    exact ⟨Complex.ofReal_im _, by simpa using Complex.normSq_nonneg (w.map A).prod.trace⟩
