import OMAStatements.S_mo_344423

open OMA.S_mo_344423

theorem OMA.solution : type_of% @OMA.S_mo_344423.main := by
  intro n hn p γ hp _
  constructor
  · rintro ⟨l,u,hl,hlu,h⟩
    by_contra hne
    let d : ℝ := p-2+γ
    have hd : d ≠ 0 := by dsimp [d]; exact fun h => hne (by linarith)
    let i : Fin n := ⟨0,hn⟩
    let z : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i 1
    let r : ℝ := (u+1)^(1/d)
    have hu : 0 < u+1 := by linarith
    have hr : 0 < r := Real.rpow_pos_of_pos hu _
    let y : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i r
    have hz : ‖z‖ = 1 := by simp [z, PiLp.norm_single]
    have hy : ‖y‖ = r := by simp [y, PiLp.norm_single, abs_of_pos hr]
    have hyn : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
    have he : r^d = u+1 := by
      dsimp [r]
      rw [← Real.rpow_mul hu.le, one_div_mul_cancel hd, Real.rpow_one]
    have hu' := (h y hyn z).2
    unfold weightedForm at hu'
    change ‖y‖^d * (‖z‖^2 + (p-2)*(inner ℝ y z / ‖y‖)^2) ≤ u*‖z‖^2 at hu'
    rw [hy, he, hz, one_pow, mul_one] at hu'
    nlinarith [mul_nonneg hu.le (mul_nonneg (sub_nonneg.mpr hp)
      (sq_nonneg (inner ℝ y z / r)))]
  · intro hγ
    refine ⟨1,p-1,by norm_num,by linarith,?_⟩
    intro y hy z
    unfold weightedForm
    rw [show p-2+γ = 0 by linarith, Real.rpow_zero, one_mul, one_mul]
    have hY := norm_pos_iff.mpr hy
    have hCS := norm_inner_le_norm (𝕜 := ℝ) y z
    rw [Real.norm_eq_abs] at hCS
    have h1 : |inner ℝ y z / ‖y‖| ≤ ‖z‖ := by
      rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]
      exact hCS.trans_eq (mul_comm _ _)
    have hq : (inner ℝ y z / ‖y‖)^2 ≤ ‖z‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _))
    · nlinarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hp)]
