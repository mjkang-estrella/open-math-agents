import Mathlib

/-!
For https://mathoverflow.net/questions/124903 the issue in Liverani's
central limit theorem is whether the limiting reverse martingale
difference still has zero conditional expectation. The family D a
represents the approximants for parameters a greater than one, m is
the sigma-field at time one, and Z is their almost sure right limit.
The uniform L² bound is the second-moment estimate already established
in the argument, using the summable correlations. The missing passage
to the limit depends only on these properties, so the result is stated
on any probability space.

David answered the question on MathOverflow after discussion with Ian
Morris, using a weak L² limit. The proof here gives the passage through L¹.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_124903
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem main : ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ mΩ → ∀ (D : ℝ → Ω → ℝ) (Z : Ω → ℝ),
    (∀ a > 1, AEStronglyMeasurable[mΩ] (D a) μ) →
    (∃ C : ℝ≥0, ∀ a > 1, eLpNorm (D a) 2 μ ≤ C) →
    (∀ a > 1, μ[D a | m] =ᵐ[μ] 0) →
    (∀ᵐ x ∂μ, Tendsto (fun a => D a x) (𝓝[>] 1) (𝓝 (Z x))) →
    MemLp Z 2 μ ∧ μ[Z | m] =ᵐ[μ] 0 := by
  sorry

end OMA.S_mo_124903

