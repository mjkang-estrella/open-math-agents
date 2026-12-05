import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε hε1 φ₁ φ₂ K hsum hleft hright hlip
  have hneg : -ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpos : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε1.le⟩
  have hval := hsum (-ε) hneg
  rw [hright (-ε) hneg le_rfl, add_zero] at hval
  have h := hlip.dist_le_mul (-ε) hneg ε hpos
  rw [hval, hleft ε hpos le_rfl, Real.dist_eq, Real.dist_eq] at h
  norm_num at h
  rw [abs_of_neg (by linarith : -ε - ε < 0)] at h
  apply (div_le_iff₀ (by positivity : 0 < 2 * ε)).mpr
  rw [show -(-ε - ε) = 2 * ε by ring] at h
  exact h
