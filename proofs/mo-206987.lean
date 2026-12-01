import OMAStatements.S_mo_206987

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score hError hProduct hIdentity K hK hScore
  have hBound : (∫ ω, (θhat ω - θ) * score ω ∂μ) ≤
      ∫ ω, K * |θhat ω - θ| ∂μ := by
    apply integral_mono_ae hProduct (hError.abs.const_mul K)
    filter_upwards [hScore] with ω hω
    calc
      (θhat ω - θ) * score ω ≤ |(θhat ω - θ) * score ω| := le_abs_self _
      _ = |θhat ω - θ| * |score ω| := abs_mul _ _
      _ ≤ |θhat ω - θ| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ = K * |θhat ω - θ| := mul_comm _ _
  rw [hIdentity, integral_const_mul] at hBound
  exact (div_le_iff₀ hK).2 (by simpa [mul_comm] using hBound)
