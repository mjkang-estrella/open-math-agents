import OMAStatements.S_mo_237986

open OMA.S_mo_237986

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  have hp (a y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (a * z)) (Real.exp (a * y) * a) y := by
    simpa using ((hasDerivAt_id y).const_mul a).exp
  have hL : deriv L = fun x => Real.exp (2 * x) := by
    funext x
    unfold L
    rw [((hp 2 x).div_const 2).deriv]
    ring
  have hR : deriv R = fun x => Real.exp (-2 * x) := by
    funext x
    unfold R
    rw [((hp (-2) x).div_const 2 |>.const_sub 1).deriv]
    ring
  intro x
  rw [hL, hR, (hp 2 x).deriv, (hp (-2) x).deriv, (hp 2 0).deriv, (hp (-2) 0).deriv]
  norm_num [L, R]
  constructor <;> ring
