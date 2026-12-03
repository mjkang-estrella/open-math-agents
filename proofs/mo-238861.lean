import OMAStatements.S_mo_238861

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    rw [show f y * g x - f x * g y = -(f x * g y - f y * g x) by ring,
      show y - x = -(x - y) by ring, neg_div_neg_eq]
  · let F (x : ℝ) := f x * g a - f a * g x
    have hF : HasDerivAt F (deriv f a * g a - f a * deriv g a) a :=
      (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    simpa only [F, slope_fun_def_field, sub_self, sub_zero] using hF.tendsto_slope
