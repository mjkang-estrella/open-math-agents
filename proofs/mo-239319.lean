import OMAStatements.S_mo_239319

open OMA.S_mo_239319
theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hd (t : ℝ) : HasDerivAt g (-t*g t) t := by
    apply ((((hasDerivAt_id t).pow 2).div_const 2).neg.exp).congr_deriv
    simp [g, id] <;> ring
  have hdd (t : ℝ) : HasDerivAt (fun s => -s*g s) ((t^2-1)*g t) t := by
    apply ((hasDerivAt_id t).neg.mul (hd t)).congr_deriv
    simp [id] <;> ring
  have dx : deriv (fun t => F t y z) = fun t => -t*g t*g y*g z :=
    funext fun t => (((hd t).mul_const (g y)).mul_const (g z)).deriv
  have dy : deriv (fun t => F x t z) = fun t => g x*(-t*g t)*g z :=
    funext fun t => (((hd t).const_mul (g x)).mul_const (g z)).deriv
  have dz : deriv (fun t => F x y t) = fun t => (g x*g y)*(-t*g t) :=
    funext fun t => ((hd t).const_mul (g x*g y)).deriv
  rw [dx, dy, dz]
  rw [(((hdd x).mul_const (g y)).mul_const (g z)).deriv,
    (((hdd y).const_mul (g x)).mul_const (g z)).deriv,
    ((hdd z).const_mul (g x*g y)).deriv]
  unfold F
  ring
