import OMAStatements.S_arxiv_2511_17811
import Mathlib

open OMA.S_arxiv_2511_17811

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_17811.main := by
  intro P _ _ s hs c hdiv hsq
  ext q p
  have h0 := congrFun (congrFun hsq q) p
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h0 ⊢
  unfold invariantDifferential
  have : ∀ r, (s q / s r) * c q r * ((s r / s p) * c r p) = (s q / s p) * (c q r * c r p) := by
    intro r
    by_cases h1 : c q r = 0
    · simp [h1]
    by_cases h2 : c r p = 0
    · simp [h2]
    obtain ⟨u, hu⟩ := hdiv q r h1
    obtain ⟨v, hv⟩ := hdiv r p h2
    have hr := (hs r).ne'
    have hp := (hs p).ne'
    have e1 : s q / s r = u := by rw [hu, Int.mul_ediv_cancel_left _ hr]
    have e2 : s r / s p = v := by rw [hv, Int.mul_ediv_cancel_left _ hp]
    have e3 : s q / s p = v * u := by
      rw [hu, hv, show s p * v * u = s p * (v * u) by ring, Int.mul_ediv_cancel_left _ hp]
    rw [e1, e2, e3]
    ring
  simp only [this, ← Finset.mul_sum, h0, mul_zero]
