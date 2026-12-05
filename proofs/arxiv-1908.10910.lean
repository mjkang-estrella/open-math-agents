import OMAStatements.S_arxiv_1908_10910

open OMA.S_arxiv_1908_10910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp hq hs1 hs2
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  set R := Real.sqrt (1 - s ^ 2) with hR
  have hsq : 0 < R := Real.sqrt_pos.mpr hpos
  have hsq2 : R ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  have hder : HasDerivAt (sprayQ p q) (q - p * s / R) s := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
      have := (hasDerivAt_pow 2 s).const_sub 1
      exact this.congr_deriv (by ring)
    have h2 := (h1.sqrt hpos.ne').const_mul p
    have h3 := h2.add ((hasDerivAt_id s).const_mul q)
    show HasDerivAt (fun y => p * Real.sqrt (1 - y ^ 2) + q * y) _ s
    refine h3.congr_deriv ?_
    rw [← hR]
    field_simp
    ring
  have hd : deriv (sprayQ p q) s = q - p * s / R := hder.deriv
  have hQ : sprayQ p q s = p * R + q * s := rfl
  have key : sprayQ p q s - s * deriv (sprayQ p q) s = p / R := by
    rw [hd, hQ, eq_div_iff hsq.ne']
    have e : (p * R + q * s - s * (q - p * s / R)) * R = p * R ^ 2 + p * s ^ 2 := by
      field_simp; ring
    rw [e, hsq2]; ring
  have key2 : 1 + s * sprayQ p q s + (1 - s ^ 2) * deriv (sprayQ p q) s = 1 + q := by
    rw [hd, hQ, ← hsq2]
    field_simp
    linear_combination q * hsq2
  constructor
  · unfold sprayTheta
    rw [key, key2]
    field_simp
  · rw [key, hd]
    field_simp
    ring
