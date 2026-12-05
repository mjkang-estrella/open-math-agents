import OMAStatements.S_mo_227873

open scoped Matrix.Norms.Frobenius
open OMA.S_mo_227873 in
theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  classical
  intro 𝕜 _ m n A B ε δ hε hδ hab
  have hex (M : Matrix (Fin m) (Fin n) 𝕜) (r : ℝ) (hr : 0 ≤ r) :
      ∃ k : ℕ, ∃ N : Matrix (Fin m) (Fin n) 𝕜, dist M N ≤ r ∧ N.rank = k :=
    ⟨M.rank, M, by simpa using hr, rfl⟩
  have spec (M : Matrix (Fin m) (Fin n) 𝕜) (r : ℝ) (hr : 0 ≤ r) :
      ∃ N : Matrix (Fin m) (Fin n) 𝕜, dist M N ≤ r ∧ N.rank = toleranceRank M r hr := by
    unfold toleranceRank
    exact Nat.find_spec (hex M r hr)
  have least (M N : Matrix (Fin m) (Fin n) 𝕜) (r : ℝ) (hr : 0 ≤ r) (hd : dist M N ≤ r) :
      toleranceRank M r hr ≤ N.rank := by
    unfold toleranceRank
    exact Nat.find_min' (hex M r hr) ⟨N, hd, rfl⟩
  obtain ⟨A₀, hd₀, hr₀⟩ := spec A 0 le_rfl
  obtain ⟨A', hda, hra⟩ := spec A ε hε
  obtain ⟨B', hdb, hrb⟩ := spec B ε hε
  refine ⟨?_, ?_, ?_⟩
  · have he : A₀ = A := (dist_eq_zero.mp (le_antisymm hd₀ dist_nonneg)).symm
    simpa [he] using hr₀.symm
  · rw [← hrb]
    exact least _ _ _ _ ((dist_triangle A B B').trans (by linarith))
  · rw [← hra]
    rw [dist_comm] at hab
    exact least _ _ _ _ ((dist_triangle B A A').trans (by linarith))
