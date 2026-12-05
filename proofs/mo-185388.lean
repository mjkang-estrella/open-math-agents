import OMAStatements.S_mo_185388
import Mathlib

open OMA.S_mo_185388

theorem OMA.solution : type_of% @OMA.S_mo_185388.main := by
  constructor
  · intro t
    have harg : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hc := (Real.hasDerivAt_cos (2 * t)).comp t harg
    have hs := (Real.hasDerivAt_sin (2 * t)).comp t harg
    have hc' := Real.hasDerivAt_cos t
    have hs' := Real.hasDerivAt_sin t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show x1 t = -Real.sin t + -Real.sin (2 * t) * 2 by unfold x1; ring]
      exact (hc'.add hc).add_const 1
    · rw [show y1 t = Real.cos t + Real.cos (2 * t) * 2 by unfold y1; ring]
      exact hs'.add hs
    · rw [show x2 t = -Real.cos t - 2 * (Real.cos (2 * t) * 2) by unfold x2; ring]
      exact hs'.neg.sub (hs.const_mul 2)
    · rw [show y2 t = -Real.sin t + 2 * (-Real.sin (2 * t) * 2) by unfold y2; ring]
      exact hc'.add (hc.const_mul 2)
  · intro t
    have hangle : Real.cos t * Real.cos (2 * t) + Real.sin t * Real.sin (2 * t) =
        Real.cos t := by
      have hc := Real.cos_sub (2 * t) t
      rw [show 2 * t - t = t by ring] at hc
      linarith [hc]
    have hsq : x1 t ^ 2 + y1 t ^ 2 = 5 + 4 * Real.cos t := by
      unfold x1 y1
      nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (2 * t)]
    have hdet : x1 t * y2 t - x2 t * y1 t = 9 + 6 * Real.cos t := by
      unfold x1 x2 y1 y2
      nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (2 * t)]
    have hpos : 0 < 5 + 4 * Real.cos t := by linarith [Real.neg_one_le_cos t]
    have hd : 0 < 9 + 6 * Real.cos t := by linarith [Real.neg_one_le_cos t]
    rw [hsq, hdet, abs_of_pos hd]
    have hroot : (5 + 4 * Real.cos t) ^ (3 / 2 : ℝ) =
        (5 + 4 * Real.cos t) * Real.sqrt (5 + 4 * Real.cos t) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hroot, div_eq_iff hd.ne']
    have hsqrt := Real.sqrt_pos.2 hpos
    constructor
    · intro he
      nlinarith
    · intro he
      rw [he]
      ring
