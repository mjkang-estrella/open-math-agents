import OMAStatements.S_arxiv_2212_14590

open OMA.S_arxiv_2212_14590 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_14590.main := by
  intro c n m _ hn l
  have hd₁ : HasDerivAt (fun ρ : ℝ => (flux c (ρ, m)).2) (c ^ 2 - m ^ 2 / n ^ 2) n := by
    have hd := ((hasDerivAt_const n (m ^ 2)).div (hasDerivAt_id n) hn.ne').add
      ((hasDerivAt_id n).mul_const (c ^ 2))
    convert hd using 1 <;> first | rfl | (simp [id] <;> ring)
  have hd₂ : HasDerivAt (fun j : ℝ => (flux c (n, j)).2) (2 * m / n) m := by
    simpa [flux] using (((hasDerivAt_id m).pow 2).div_const n).add_const (n * c ^ 2)
  have hJ : fluxJacobian c n m = !![0, 1; c ^ 2 - m ^ 2 / n ^ 2, 2 * m / n] := by
    rw [fluxJacobian, hd₁.deriv, hd₂.deriv]
    simp [flux]
  rw [spectrum.mem_iff, hJ, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
  norm_num
  rw [show l * (l - 2 * m / n) - (c ^ 2 - m ^ 2 / n ^ 2) =
    (l - (m / n + c)) * (l - (m / n - c)) by field_simp; ring, mul_eq_zero]
  simp only [sub_eq_zero]
