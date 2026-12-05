import OMAStatements.S_mo_350368

open Filter OMA.S_mo_350368 in
theorem OMA.solution : type_of% @OMA.S_mo_350368.main := by
  have bound (a : ℝ) (ha : 0≤a) (hu : a<Real.pi/2) (x t : ℝ) (hx : 0<x)
      (harg : |(parameter x t).arg| ≤ a) : |t| ≤ 1/(2*Real.pi*Real.cos a) := by
    let z := parameter x t
    have hcos : 0<Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hu⟩
    have hcmp : Real.cos a ≤ Real.cos z.arg := by
      rw [← Real.cos_abs z.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
    have him : 2*Real.pi*|t|/x ≤ ‖z‖ := by
      simpa [z,parameter,abs_div,abs_mul,abs_of_pos hx,abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm z
    have hcell := mul_le_mul_of_nonneg_left him hcos.le
    have hz := mul_le_mul_of_nonneg_right hcmp (norm_nonneg z)
    rw [mul_comm (Real.cos z.arg),Complex.norm_mul_cos_arg] at hz
    change Real.cos a * ‖z‖ ≤ 1/x at hz
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := hcell.trans hz
    field_simp [hx.ne'] at hh
    linarith only [hh]
  constructor
  · exact bound
  · intro a ha hu
    filter_upwards [eventually_gt_atTop (max 0 (1/(2*Real.pi*Real.cos a)))] with x hx
    have hp : 0<x := (le_max_left _ _).trans_lt hx
    refine ⟨by rw [abs_of_pos hp]; linarith,?_,?_⟩
    · by_contra! h
      have hb := bound a ha hu x x hp h
      rw [abs_of_pos hp] at hb
      linarith [le_max_right 0 (1/(2*Real.pi*Real.cos a))]
    · have he : (parameter x x).im = -(2*Real.pi) := by
        dsimp [parameter]; field_simp <;> ring
      simpa [he, abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm (parameter x x)
