import OMAStatements.S_mo_206832

open OMA.S_mo_206832 in
theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  let t := min (1/2) (ε/9)
  have hpos : 0 < t := lt_min (by norm_num) (by positivity)
  have h₁ : t ≤ 1/2 := min_le_left .. 
  have h₂ : t ≤ ε/9 := min_le_right ..
  refine ⟨t,hpos,by linarith,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  have hv : 1-t-(1+t) = -(2*t) := by ring
  have hp : 0 ≤ 2*t := by positivity
  simp [euclid,hv, Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
  have hs : Real.sqrt ((2*t)^2+(2*t)^2) ≤ 4*t := by
    apply (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [sq_nonneg t]⟩
  linarith
