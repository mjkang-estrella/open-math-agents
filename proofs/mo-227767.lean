import OMAStatements.S_mo_227767

open MeasureTheory Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c,hc,h⟩
  have hc0 : 0 < c := by linarith
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  have hi : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  let r : ℝ := (1 + c⁻¹) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hr' : r < 1/2 := by dsimp [r]; linarith
  let x : I := ⟨1/2, by constructor <;> norm_num⟩
  have hdiam : Metric.diam (Icc (0 : ℝ) 1) / 2 = 1/2 := by
    rw [Real.diam_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have he : Subtype.val '' Metric.ball x r = Metric.ball (1/2 : ℝ) r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      have hh : |y-1/2| < r := hy
      have hh' := abs_lt.mp hh
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
      exact ⟨⟨y,hyI⟩,hy,rfl⟩
  have hv : (volume (Metric.ball x r)).toReal = 2*r := by
    rw [unitInterval.volume_apply,he,Real.volume_ball,ENNReal.toReal_ofReal (by positivity)]
  have hm : (volume (Metric.ball x (2*r))).toReal ≤ 1 := by
    exact measureReal_le_one
  have hh := h x r hr (hdiam.symm ▸ hr')
  rw [hv] at hh
  have hp : c*c⁻¹=1 := mul_inv_cancel₀ (ne_of_gt hc0)
  have hproduct : c*(2*r)=(c+1)/2 := by
    dsimp [r]
    linarith only [show c*(2*((1+c⁻¹)/4)) = (c+c*c⁻¹)/2 by ring, hp]
  rw [hproduct] at hh
  linarith
