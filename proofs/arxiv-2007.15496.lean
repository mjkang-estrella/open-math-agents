import OMAStatements.S_arxiv_2007_15496

open OMA.S_arxiv_2007_15496
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496.main := by
  intro n d nR z grid μ O p
  let K := (∑ i, (‖μ‖ ^ 2 + 2 * ⟪μ, O (z i)⟫_ℝ)) -
    (∑ i, 2 * ⟪μ, O (grid i)⟫_ℝ)
  have shift (q : Equiv.Perm (Fin n)) :
      (∑ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2) =
        (∑ i, dist (z i) (grid (q i)) ^ 2) + K := by
    calc
      _ = ∑ i, (dist (z i) (grid (q i)) ^ 2 +
          (‖μ‖ ^ 2 + 2 * ⟪μ, O (z i)⟫_ℝ - 2 * ⟪μ, O (grid (q i))⟫_ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [dist_eq_norm, add_sub_assoc, ← map_sub, norm_add_sq_real,
          O.norm_map, map_sub, inner_sub_right, dist_eq_norm]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib (f := fun i => dist (z i) (grid (q i)) ^ 2),
          Finset.sum_sub_distrib, K]
        rw [Equiv.sum_comp (q : Fin n ≃ Fin n) (fun i => 2 * ⟪μ, O (grid i)⟫_ℝ)]
  refine ⟨?_, fun i => by simp [rank], ?_⟩
  · unfold IsAssignment
    simp only [shift, add_le_add_iff_right]
  · intro i j
    have hd (v : Point d) : direction (O v) = O (direction v) := by simp [direction]
    rw [hd, hd, O.inner_map_map]
