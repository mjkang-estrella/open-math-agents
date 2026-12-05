import OMAStatements.S_arxiv_2201_11146

open OMA.S_arxiv_2201_11146 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_11146.main := by
  intro c ω t δ mass x₀ ν q hm hm0 h0 h1 h2 hw1 hw2 hprod hw0 hd
  let M₁ := ∫ x, c t x * q x
  let A (ξ x : ℝ) := c t x * q x ^ 2 - (c t x * q x) * (2*ξ) + c t x * ξ^2
  have ha (ξ : ℝ) : Integrable (A ξ) :=
    (h2.sub (h1.mul_const _)).add (h0.mul_const _)
  have hshift (ξ x : ℝ) : c t (x+ξ) * q x ^ 2 = A ξ (x+ξ) := by
    dsimp [A,q]; ring
  have hx (ξ : ℝ) : (∫ x, interaction (c t) ω x ξ * q x ^ 2) =
      (ω ξ * ξ^2) * mass - (ω ξ * ξ) * (2*M₁) := by
    have hh (x : ℝ) : interaction (c t) ω x ξ * q x ^ 2 =
        (A ξ (x+ξ) - c t x * q x^2) * ω ξ := by
      unfold interaction
      rw [← hshift]
      ring
    simp_rw [hh]
    rw [integral_mul_const, integral_sub _ h2, integral_add_right_eq_self,
      show (∫ x, A ξ x) = (∫ x, c t x*q x^2) - M₁*(2*ξ) + mass*ξ^2 by
        unfold A M₁
        have hs := integral_add (h2.sub (h1.mul_const (2*ξ))) (h0.mul_const (ξ^2))
        simp only [Pi.sub_apply] at hs
        rw [hs,integral_sub h2 (h1.mul_const (2*ξ)),integral_mul_const,integral_mul_const,hm]]
    · ring
    · exact (measurePreserving_add_right volume ξ).integrable_comp_emb
        (Homeomorph.addRight ξ).measurableEmbedding |>.mpr (ha ξ)
  have he : (∫ x, (∫ ξ, interaction (c t) ω x ξ ∂ν) * q x ^ 2) =
      (∫ ξ, ω ξ * ξ^2 ∂ν) * mass := by
    simp_rw [← integral_mul_const]
    rw [integral_integral_swap hprod]
    simp_rw [hx]
    rw [integral_sub (hw2.mul_const _) (hw1.mul_const _), integral_mul_const,
      integral_mul_const, hw0,zero_mul,sub_zero]
  rwa [he,mul_div_cancel_right₀ _ hm0] at hd
