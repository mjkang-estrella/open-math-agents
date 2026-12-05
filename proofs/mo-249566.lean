import OMAStatements.S_mo_249566
import Mathlib

open OMA.S_mo_249566 Set

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  constructor
  · intro x y F G hx hy hF hG
    let s := Real.sqrt (x^2+y^2)
    have hs : s^2=x^2+y^2 := Real.sq_sqrt (by positivity)
    have hspos : 0 ≤ s := Real.sqrt_nonneg _
    have hxl : x ≤ s := by nlinarith [sq_nonneg y]
    have hpoly : (F-x*(x+s))*(F-x*(x-s)) = F^2-x^2*(2*F+y^2) := by
      linear_combination -(x^2)*hs
    constructor
    · rintro ⟨he,hg⟩
      have hgz : (G-y^2)*G=0 := by linarith only [hg] -- normalized polynomial identity
      have hG' := sub_eq_zero.mp ((mul_eq_zero.mp hgz).resolve_right hG.ne')
      rw [hG'] at he
      have hp : (F-x*(x+s))*(F-x*(x-s))=0 := by rw [hpoly,he,sub_self]
      exact ⟨hG', sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
        (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr hxl)]))⟩
    · rintro ⟨rfl, h⟩
      change F=x*(x+s) at h
      rw [← sub_eq_zero, ← hpoly,h]
      constructor <;> ring
  · intro h
    let p : ℝ × ℝ := (1,1/10)
    let q : ℝ × ℝ := (4/5,3/2)
    have hp : p ∈ {x ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) | 2 ≤ fSol x} := by
      refine ⟨⟨by norm_num [p], by norm_num [p]⟩,?_⟩
      norm_num [p,fSol]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 101), Real.sqrt_nonneg 101]
    have hq : q ∈ {x ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) | 2 ≤ fSol x} := by
      refine ⟨⟨by norm_num [q], by norm_num [q]⟩,?_⟩
      norm_num [q,fSol, Real.sqrt_div]
    have hh := (h 2 hp hq (a := (1/2:ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [p,q,fSol] at hh
    have ht : Real.sqrt 29 < 11/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)]
    have hu : 22/5 < Real.sqrt 20 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 20), Real.sqrt_nonneg 20]
    have hv : Real.sqrt 29 / Real.sqrt 20 < 5/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
