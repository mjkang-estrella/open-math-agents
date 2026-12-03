import Mathlib

/-!
https://mathoverflow.net/questions/154666 asks for a polynomial rate in
the central limit theorem for triangular arrays with independent and
identically distributed entries within each row. The author explicitly
allows any exponent between zero and one half. We prove the exponent
one eighth by smooth replacement. The law μ of one entry is taken after
subtracting the row mean and dividing by its positive standard deviation.
Its first two moments are therefore zero and one. The convolution power
is exactly the law of the independent row sum. The threshold scales by
the square root of the row length. The constant is universal, so uniformly
bounded standardized third absolute moments suffice even if the row
law changes at every n. A MathOverflow comment cites the stronger
classical Berry–Esseen bound. There is no posted answer.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_154666
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

noncomputable def row (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => μ ∗ row μ n

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0<n →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], MemLp (id : ℝ → ℝ) 3 μ →
    (∫ y, y ∂μ)=0 → (∫ y, y^2 ∂μ)=1 → ∀ x : ℝ,
    |cdf (row μ n) (Real.sqrt n*x) - cdf (gaussianReal 0 1) x| ≤
      C*(1 + ∫ y, |y|^3 ∂μ)*(n : ℝ)^(-(1/8 : ℝ)) := by
  sorry
end OMA.S_mo_154666
