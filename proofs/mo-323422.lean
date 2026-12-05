import OMAStatements.S_mo_323422
import Mathlib

open Filter Set
open scoped Topology
open OMA.S_mo_323422

theorem OMA.solution : type_of% @OMA.S_mo_323422.main := by
  intro g b hb hg
  have hb1 : 0 < 1 + 2*b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have he : 1 ≤ Real.exp (2*t) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      positivity
    have h : 1 + 2*b ≤ (1 + 2*b) * Real.exp (2*t) := by
      simpa using mul_le_mul_of_nonneg_left he hb1.le
    simp [sol, h, hb1.ne']
  · intro x hx hxb
    have h : ¬ 1 + 2*b ≤ (1 + 2*x) * Real.exp (2*0) := by simp; linarith
    rw [sol, if_neg h]
  · intro t x ht hx hxb hne
    let F (s : ℝ) := sol g b s x
    let G (y : ℝ) := (1+2*y)*sol g b t y
    have hx1 : 0 < 1+2*x := by linarith
    have hct : Continuous (fun s : ℝ => (1+2*x)*Real.exp (2*s)) := by fun_prop
    have hcx : Continuous (fun y : ℝ => (1+2*y)*Real.exp (2*t)) := by fun_prop
    have finish (c : ℝ) (hF : HasDerivAt F c t) (hG : HasDerivAt G c x) :
        DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ G x ∧ deriv F t = deriv G x :=
      ⟨hF.differentiableAt, hG.differentiableAt, hF.deriv.trans hG.deriv.symm⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hFt : F =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt hct continuous_const).mem_nhds hlt] with s hs
        have hs : (1+2*x)*Real.exp (2*s) < 1+2*b := hs
        simp [F, sol, not_le.mpr hs]
      have hGx : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt hcx continuous_const).mem_nhds hlt] with y hy
        have hy : (1+2*y)*Real.exp (2*t) < 1+2*b := hy
        simp [G, sol, not_le.mpr hy]
      exact finish 0 ((hasDerivAt_const t 0).congr_of_eventuallyEq hFt)
        ((hasDerivAt_const x 0).congr_of_eventuallyEq hGx)
    · let a := (1+2*b)/(1+2*x)
      let shift (y : ℝ) := Real.log ((1+2*y)/(1+2*b))/2
      have hFt : F =ᶠ[𝓝 t] fun s => a * g (s + shift x) := by
        filter_upwards [(isOpen_lt continuous_const hct).mem_nhds hgt] with s hs
        have hs : 1+2*b < (1+2*x)*Real.exp (2*s) := hs
        simp [F, sol, hs.le, a, shift]
      have hGx : G =ᶠ[𝓝 x] fun y => (1+2*b) * g (t + shift y) := by
        filter_upwards [(isOpen_lt continuous_const hcx).mem_nhds hgt] with y hy
        have hy : 1+2*b < (1+2*y)*Real.exp (2*t) := hy
        have hy' : 0 < 1+2*y := by
          by_contra! hn
          linarith [mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_nonneg (2*t))]
        simp only [G, sol, if_pos hy.le, shift]
        field_simp
      let c := deriv g (t + shift x)
      have hg' : HasDerivAt g c (t+shift x) := (hg _).hasDerivAt
      have hF := (hg'.comp t ((hasDerivAt_id t).add_const (shift x))).const_mul a
      have hF' : HasDerivAt (fun s => a*g (s+shift x)) (a*c) t := by
        simpa only [id_eq, Function.comp_apply, mul_one] using hF
      have hlin : HasDerivAt (fun y : ℝ => (1+2*y)/(1+2*b)) (2/(1+2*b)) x := by
        simpa only [id_eq, Pi.add_apply, mul_one, zero_add] using
          ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).div_const (1+2*b)
      have hshift : HasDerivAt shift (1/(1+2*x)) x := by
        have hd := ((Real.hasDerivAt_log (div_ne_zero hx1.ne' hb1.ne')).comp x hlin).div_const 2
        have hh : HasDerivAt shift ((((1+2*x)/(1+2*b))⁻¹ * (2/(1+2*b))) / 2) x := hd
        have he : (((1+2*x)/(1+2*b))⁻¹ * (2/(1+2*b))) / 2 = 1/(1+2*x) := by
          field_simp
        rwa [he] at hh
      have hG := (hg'.comp x (hshift.const_add t)).const_mul (1+2*b)
      have hG' : HasDerivAt (fun y => (1+2*b)*g (t+shift y)) (a*c) x := by
        have hh : HasDerivAt (fun y => (1+2*b)*g (t+shift y)) ((1+2*b)*(c*(1/(1+2*x)))) x := hG
        have he : (1+2*b)*(c*(1/(1+2*x))) = a*c := by dsimp [a]; ring
        rwa [he] at hh
      exact finish (a*c) (hF'.congr_of_eventuallyEq hFt) (hG'.congr_of_eventuallyEq hGx)
