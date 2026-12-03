import Mathlib

namespace OMA.S_mo_342097

open MeasureTheory Polynomial ProbabilityTheory

/-- https://mathoverflow.net/questions/342097 asks for a nonasymptotic lower
bound on every nonzero normalized probabilists' Hermite coefficient of tanh
and the density of the large coefficients. We use the standard Gaussian
density exactly once and divide the monic probabilists' polynomial by the
square root of its factorial norm squared. Every even coefficient vanishes
and every odd coefficient has the indicated alternating sign and an explicit
lower bound exponential in the square root of the index. Thus all the odd
indices meet the requested scale.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella -/
noncomputable def weight (k : ℕ) (x : ℝ) : ℝ :=
  aeval x (hermite k) * gaussianPDFReal 0 1 x

noncomputable def coeff (k : ℕ) : ℝ :=
  (∫ x : ℝ, weight k x * Real.tanh x) / Real.sqrt k.factorial

theorem main : (∀ n : ℕ, coeff (2*n)=0) ∧
    ∀ n : ℕ, Real.exp (-(Real.pi+6)*(Real.sqrt (2*(n:ℝ)+1)+1)) ≤
      (-1:ℝ)^n * coeff (2*n+1) := by
  sorry

end OMA.S_mo_342097
