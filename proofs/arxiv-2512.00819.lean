import OMAStatements.S_arxiv_2512_00819

open OMA.S_arxiv_2512_00819 in
theorem OMA.X_arxiv_2512_00819.omega_pow {F : Type*} [Field F] (qHalf : Fˣ) (n : ℕ) (k : ℤ)
    (a b : Fin (n+1)) :
    (↑(omega qHalf n ^ k) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) a b =
      if a = b then ((qHalf : F) ^ (twiceWeight n a * k)) else 0 := by
  unfold omega
  rw [← map_zpow, Units.coe_map]
  simp [Matrix.diagonal_apply, diagonalWeights, zpow_mul]

open OMA.S_arxiv_2512_00819 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819.main := by
  intro F _ _ _ q qHalf _ _ m n _ _
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.blockDiagonal_apply]
  unfold rHat
  rw [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, OMA.X_arxiv_2512_00819.omega_pow]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · rw [if_neg (by simp [hab]), if_neg hab]
  · rw [if_neg (by simp [hij]), if_neg hij]
