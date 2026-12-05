import OMAStatements.S_arxiv_1908_06041

open OMA.S_arxiv_1908_06041 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ k _ α
  let u := Complex.cot (2*(a:ℂ)*k)
  let v := (Complex.sin (2*(a:ℂ)*k))⁻¹
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hd : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - intervalDtN a k).det =
      (α-k*(v-u)) * (α-k*(-v-u)) := by
    simp [det_fin_two, algebraMap_eq_diagonal, intervalDtN, u, v, diagonal_apply]
    <;> ring
  rw [hd, mul_eq_zero, sub_eq_zero, sub_eq_zero]
