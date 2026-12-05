import OMAStatements.S_arxiv_2302_03344

open OMA.S_arxiv_2302_03344 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03344.main := by
  intro a b ha hb uL vL uR vR hu hv hr h₀
  have expansion (z : ℝ) :
      coefficient uL vL uR vR z = -!![0, vR z * (uL z - uR z); uR z * (vL z - vR z), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coefficient, density, exchange, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨fun z hz => ⟨expansion z, ?_⟩, ?_⟩
  · have hs := hr z hz
    field_simp [(hu z hz).ne', (hv z hz).ne'] at hs
    rw [expansion, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith only [hs]
  · have hmem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
    have huv : uR 0 = uL 0 := by
      simpa only [one_mul] using (div_eq_iff (hu 0 hmem).ne').mp h₀
    have hvv : vR 0 = vL 0 := by
      have hh : vR 0 / vL 0 = 1 := (hr 0 hmem).symm.trans h₀
      simpa only [one_mul] using (div_eq_iff (hv 0 hmem).ne').mp hh
    rw [expansion, huv, hvv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [expansion]
