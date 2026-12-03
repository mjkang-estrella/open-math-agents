import Mathlib

/-!
MathOverflow question https://mathoverflow.net/questions/450707 asks for a heavy-tailed
linear regression gradient with an explicit generalized central limit theorem and stable index.
We take the suggested symmetric unit-scale α-stable feature with 1 < α < 2 and any
independent integrable centered residual, including Gaussian or Rademacher noise. Product
measure encodes independence and convolution powers encode independent repeated sampling.
At each nonzero slope error D the uncentered gradient sum divided by n^(2/α) converges
weakly to a fully skewed strictly stable law of index α/2. We specify its characteristic
function using the positive α-moment of a centered Gaussian of variance two.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_450707
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable def gradientLaw (μ ρ : ProbabilityMeasure ℝ) (D : ℝ) : ProbabilityMeasure ℝ :=
  (μ.prod ρ).map (f := fun p : ℝ × ℝ => D * p.1^2 + p.1*p.2) (by fun_prop)

noncomputable def sumLaw (ν : ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure ℝ
  | 0 => ⟨Measure.dirac 0, inferInstance⟩
  | n+1 => ((sumLaw ν n).prod ν).map (f := fun p : ℝ × ℝ => p.1+p.2) (by fun_prop)

noncomputable def normalized (ν : ProbabilityMeasure ℝ) (α : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (sumLaw ν n).map (f := fun x : ℝ => (n:ℝ)^(-(2/α))*x) (by fun_prop)

noncomputable def moment (α : ℝ) : ℝ := ∫ z : ℝ, |z|^α ∂gaussianReal 0 2

theorem main : ∀ (α D : ℝ) (μ ρ : ProbabilityMeasure ℝ),
    1 < α → α < 2 → D ≠ 0 →
    (∀ t : ℝ, charFun (μ : Measure ℝ) t = (Real.exp (-|t|^α) : ℂ)) →
    Integrable id (μ : Measure ℝ) → Integrable id (ρ : Measure ℝ) →
    (∫ e : ℝ, e ∂(ρ : Measure ℝ)) = 0 →
    0 < moment α ∧ ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (normalized (gradientLaw μ ρ D) α) atTop (𝓝 ν) ∧
      ∀ t : ℝ, charFun (ν : Measure ℝ) t =
        Complex.exp (-((moment α : ℝ) : ℂ) * (-Complex.I*(D*t:ℝ))^((α/2:ℝ):ℂ)) := by sorry

end OMA.S_mo_450707

