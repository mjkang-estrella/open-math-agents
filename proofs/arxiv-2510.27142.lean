import OMAStatements.S_arxiv_2510_27142

open Finset OMA.S_arxiv_2510_27142

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  have hs (z : ℂˣ) : sinhFactor z = (-1:ℂ) * sinhFactor z⁻¹ := by
    simp [sinhFactor]
  have h₁ (w : ℂˣ) : sinhFactor (u*w⁻¹) = (-1:ℂ)*sinhFactor (u⁻¹*w) := by
    rw [hs (u*w⁻¹)]
    simp [mul_comm]
  have h₂ (w : ℂˣ) : sinhFactor (u*w) = (-1:ℂ)*sinhFactor (u⁻¹*w⁻¹) := by
    rw [hs (u*w)]
    simp [mul_comm]
  unfold nekrasov
  rw [show -(-k-1)-1 = k by abel]
  simp_rw [h₁, h₂, prod_mul_distrib, prod_const, pow_add]
  ring
