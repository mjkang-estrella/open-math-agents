import Mathlib

/-!
# Does the Hilbert–Schmidt kernel condition force continuous differentiability?

Source: https://mathoverflow.net/questions/79864
Credit: @mjkang-estrella

The question asks whether every compactly supported real-line homeomorphism
preserving the Lebesgue measure class and satisfying the stated square-integrable
kernel condition is continuously differentiable. Its pullback of Lebesgue measure
is the pushforward by the inverse homeomorphism. The measurable nonnegative
function d is a representative of the Radon–Nikodym derivative, specified by
the withDensity identity. Changing the representative on a null set has no
effect on the kernel condition. Compact support means agreement with the
identity off a compact interval. There is no posted MathOverflow answer.
-/

namespace OMA.S_mo_79864

open MeasureTheory

noncomputable def kernel (h d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / (p.1-p.2) - Real.sqrt (d p.1 * d p.2) / (h p.1-h p.2)

theorem main : ∀ h : ℝ ≃ₜ ℝ,
    (∃ R : ℝ, 0 < R ∧ ∀ x, R < |x| → h x = x) →
    (volume.map h.symm ≪ (volume : Measure ℝ)) →
    ((volume : Measure ℝ) ≪ volume.map h.symm) →
    (∃ d : ℝ → ℝ, Measurable d ∧ (∀ x, 0 ≤ d x) ∧
      volume.map h.symm = volume.withDensity (fun x => ENNReal.ofReal (d x)) ∧
      MemLp (kernel h d) 2 (volume.prod volume)) →
    ContDiff ℝ 1 h := by
  sorry

end OMA.S_mo_79864
