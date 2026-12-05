import OMAStatements.S_arxiv_2610_12169

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12169.main := by
  intro r A B U V factors d _ _ _ hUV hAB
  let Ui : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := ↑(U⁻¹)
  let Vi : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := ↑(V⁻¹)
  let X := Vi * B * Ui
  have hD : Matrix.diagonal (fun _ : Fin (r + 1) => d) =
      d • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) := by
    ext i j
    by_cases he : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, he]
  have hv : V.val * Vi = 1 := Units.mul_inv V
  have hu : U.val * Ui = 1 := Units.mul_inv U
  have h : Matrix.diagonal factors * X = Matrix.diagonal (fun _ => d) := calc
    _ = U.val * A * (V.val * Vi) * B * Ui := by
      rw [← hUV]
      dsimp only [X]
      noncomm_ring
    _ = U.val * (A * B) * Ui := by rw [hv, mul_one, mul_assoc U.val A B]
    _ = _ := by rw [hAB, hD, Matrix.mul_smul, mul_one, Matrix.smul_mul, hu]
  refine ⟨X 0 0, ?_⟩
  have he := congrArg (fun Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ => Z 0 0) h
  simpa [Matrix.diagonal_mul] using he.symm
