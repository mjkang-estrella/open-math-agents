import OMAStatements.S_mo_449985
import Mathlib

open OMA.S_mo_449985

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  have hd (x : ℝ) : 0 < 1 + Real.exp (-x) := by positivity
  have derivf (x : ℝ) : HasDerivAt f (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).div
      (((hasDerivAt_id x).neg.exp).const_add 1) (hd x).ne'
    change HasDerivAt (fun t : ℝ => 1 / (1 + Real.exp (-t))) _ x at h
    unfold f
    simpa [one_div, Pi.neg_apply] using h
  refine ⟨fun x => by unfold h; positivity, ?_, ?_, ?_, derivf, ?_⟩
  · unfold h
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (hd x).ne')
  · unfold f
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => (hd x).ne')
  · refine ⟨0, 1, fun hf => ?_⟩
    have he : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hlt : (1 : ℝ) / (1 + Real.exp 0) < 1 / (1 + Real.exp (-(1 : ℝ))) :=
      one_div_lt_one_div_of_lt (hd 1) (by norm_num; linarith)
    exact hlt.ne (by simpa [f] using hf)
  · intro x
    rw [(derivf x).deriv]
    unfold f h
    field_simp [(hd x).ne', (Real.exp_pos _).ne']
