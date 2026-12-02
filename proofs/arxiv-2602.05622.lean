import OMAStatements.S_arxiv_2602_05622

open Finset

namespace OMA.X_arxiv_2602_05622

private theorem harmonic_geom (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    HasSum (fun n : ℕ => p^(n+1) * (1-p) * (harmonic (n+1) : ℝ)) (-Real.log (1-p)) := by
  let f (n : ℕ) := p^(n+1) / (n+1 : ℝ)
  let g (n : ℕ) := (1-p) * p^n
  have hf : HasSum f (-Real.log (1-p)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by simpa [abs_of_pos hp] using hp')
  have hg : HasSum g 1 := by
    have h := (hasSum_geometric_of_lt_one hp.le hp').mul_left (1-p)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hp'.ne')] at h
  have hfn : Summable fun n => ‖f n‖ := by
    have hh (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
    simpa only [Real.norm_of_nonneg (hh _)] using hf.summable
  have hgn : Summable fun n => ‖g n‖ := by
    have hh (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
    simpa only [Real.norm_of_nonneg (hh _)] using hg.summable
  have h := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq,hg.tsum_eq,mul_one] at h
  have hfun : (fun n : ℕ => p^(n+1) * (1-p) * (harmonic (n+1) : ℝ)) =
      (fun n : ℕ => ∑ k ∈ range (n+1), f k * g (n-k)) := by
    funext n
    unfold harmonic
    rw [Rat.cast_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have he : k+1+(n-k) = n+1 := by have := mem_range.mp hk; omega
    simp only [f, g, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    rw [show p^(n+1) = p^(k+1) * p^(n-k) by rw [← pow_add,he]]
    ring
  rwa [hfun]

end OMA.X_arxiv_2602_05622

open OMA.X_arxiv_2602_05622

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp hp' hl hu ha hτ
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hq' : 1-p < 1 := by linarith
  have hsub : 1-(1-p) = p := by ring
  refine ⟨?_,?_,?_⟩
  · have h := ((harmonic_geom p hp hp').sub (harmonic_geom (1-p) hq hq')).mul_left τ
    rw [hsub] at h
    rw [Real.log_div hp.ne' hq.ne', show
      τ * (Real.log p - Real.log (1-p)) = τ * (-Real.log (1-p) - -Real.log p) by ring]
    have he : (fun n : ℕ => τ * (p ^ (n + 1) * (1-p) - (1-p) ^ (n+1)*p) *
        (harmonic (n+1) : ℝ)) = fun n : ℕ =>
          τ * (p ^ (n+1) * (1-p) * (harmonic (n+1) : ℝ) -
            (1-p) ^ (n+1) * p * (harmonic (n+1) : ℝ)) := by funext n; ring
    rw [he]
    exact h
  · have h := ((hasSum_geometric_of_lt_one hp.le hp').mul_left p).add
      ((hasSum_geometric_of_lt_one hq.le hq').mul_left (1-p))
    simpa only [div_eq_mul_inv, hsub, pow_succ', Pi.add_apply] using h
  · have hden : 0 < 1-α := sub_pos.mpr ha
    have h₁ : p/(1-p) ≤ p/(1-α) :=
      div_le_div_of_nonneg_left hp.le hden (by linarith)
    have h₂ : (1-p)/p ≤ (1-p)/(1-α) :=
      div_le_div_of_nonneg_left hq.le hden hl
    have hh := add_le_add h₁ h₂
    rw [← add_div, add_sub_cancel] at hh
    linarith
