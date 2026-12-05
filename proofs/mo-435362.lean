import OMAStatements.S_mo_435362

open Real OMA.S_mo_435362 in
theorem OMA.solution : type_of% @OMA.S_mo_435362.main := by
  have hp := Real.pi_pos
  constructor
  · unfold printedProfile unconstrainedProfile
    simp [Real.arctan_one]
    have := Real.pi_gt_three
    intro he
    field_simp at he
    nlinarith
  · rintro θ ⟨h0, hπ⟩
    rcases eq_or_lt_of_le h0 with h|h0
    · subst θ; simp [correctedProfile, unconstrainedProfile]
    rcases eq_or_lt_of_le hπ with h|hπ
    · subst θ; simp [correctedProfile, unconstrainedProfile]; field_simp; ring
    let x := θ/2
    have hx : 0 < x := by dsimp [x]; linarith
    have hx' : x < π/2 := by dsimp [x]; linarith
    have hs := sin_pos_of_pos_of_lt_pi hx (by linarith : x < π)
    have hc := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith, hx'⟩)
    have hd : θ = 2*x := by dsimp [x]; ring
    have htg : sin θ / (1+cos θ) = tan x := by
      rw [hd, sin_two_mul, cos_two_mul, tan_eq_sin_div_cos]
      field_simp [hc.ne', show 1+(2*cos x^2-1) ≠ 0 by nlinarith [sq_pos_of_pos hc]]
      <;> ring
    have hcot : sin θ / (1-cos θ) = tan (π/2-x) := by
      rw [hd, sin_two_mul, cos_two_mul, tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div]
      have h := sin_sq_add_cos_sq x
      field_simp [hs.ne', show 1-(2*cos x^2-1) ≠ 0 by nlinarith [sq_pos_of_pos hs]]
      <;> nlinarith [congrArg (fun y : ℝ => cos x * y) h]
    rw [correctedProfile, unconstrainedProfile, htg, hcot,
      arctan_tan (by linarith) hx', arctan_tan (by linarith) (by linarith)]
    dsimp [x]
    field_simp
    ring
