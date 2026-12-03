import Mathlib

namespace OMA.S_mo_119318

open MeasureTheory ProbabilityTheory
open scoped NNReal

/--
https://mathoverflow.net/questions/119318

The question considers one target signal against the conditional uniform
mixture of the other signals, with independent additive Gaussian noise.
The decision regions maximize the probability of declaring the target when
it was sent, subject to an error budget under the competing mixture.

The positive variance is common to the independent coordinates. The target
is indexed separately and the competitors have a finite nonempty index set.
The coordinate product of Gaussian densities is taken against product
Lebesgue measure, so the conditional probabilities are explicit integrals.
The score is the sum, over competing signals, of their likelihood ratios
to the target, written as exponentials of affine functions. A positive
threshold gives an optimal decision set for the closed budget. For the
strict budget in the question, every feasible set can be improved while
remaining feasible. The planar example answers the hyperplane subquestion
using the canonical threshold for a nontrivial closed budget.

Already answered on MathOverflow: no.
Credit: @mjkang-estrella
-/
noncomputable def density {d : ℕ} (v : ℝ≥0) (s x : Fin d → ℝ) : ℝ :=
  ∏ k, gaussianPDFReal (s k) v (x k)

noncomputable def mixture {m d : ℕ} (v : ℝ≥0) (s : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ j, density v (s j) x) / m

noncomputable def affineScore {d : ℕ} (v : ℝ≥0) (target s x : Fin d → ℝ) : ℝ :=
  (∑ k, ((s k - target k) * x k + ((target k)^2 - (s k)^2) / 2)) / (v : ℝ)

noncomputable def score {m d : ℕ} (v : ℝ≥0) (target : Fin d → ℝ)
    (s : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j, Real.exp (affineScore v target (s j) x)

def region {m d : ℕ} (v : ℝ≥0) (target : Fin d → ℝ)
    (s : Fin m → Fin d → ℝ) (c : ℝ) : Set (Fin d → ℝ) :=
  {x | score v target s x ≤ c}

noncomputable def power {d : ℕ} (v : ℝ≥0) (target : Fin d → ℝ) (D : Set (Fin d → ℝ)) : ℝ :=
  ∫ x in D, density v target x

noncomputable def errorMass {m d : ℕ} (v : ℝ≥0) (s : Fin m → Fin d → ℝ)
    (D : Set (Fin d → ℝ)) : ℝ :=
  ∫ x in D, mixture v s x

def Polyhedral (D : Set (Fin 2 → ℝ)) : Prop :=
  ∃ F : Finset ((Fin 2 → ℝ) × ℝ),
    D = {x | ∀ p ∈ F, (∑ k, p.1 k * x k) ≤ p.2}

theorem main :
    (∀ (d m : ℕ) (v : ℝ≥0) (target : Fin (d + 1) → ℝ)
      (s : Fin (m + 1) → Fin (d + 1) → ℝ),
      v ≠ 0 → (∀ j, s j ≠ target) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∃ c : ℝ, 0 < c ∧
          MeasurableSet (region v target s c) ∧
          errorMass v s (region v target s c) = ε ∧
          ∀ D : Set (Fin (d + 1) → ℝ), MeasurableSet D →
            power v target D - power v target (region v target s c) ≤
              ((m + 1 : ℕ) : ℝ) / c * (errorMass v s D - ε)) ∧
        (∀ D : Set (Fin (d + 1) → ℝ), MeasurableSet D → errorMass v s D < ε →
          ∃ c : ℝ, MeasurableSet (region v target s c) ∧
            errorMass v s (region v target s c) < ε ∧
            power v target D < power v target (region v target s c))) ∧
    (∃ (target : Fin 2 → ℝ) (s : Fin 2 → Fin 2 → ℝ) (c : ℝ),
      Function.Injective s ∧ (∀ j, s j ≠ target) ∧ 0 < c ∧
      0 < errorMass 1 s (region 1 target s c) ∧
      errorMass 1 s (region 1 target s c) < 1 ∧
      ¬ Polyhedral (region 1 target s c) ∧
      ∀ D : Set (Fin 2 → ℝ), MeasurableSet D →
        errorMass 1 s D ≤ errorMass 1 s (region 1 target s c) →
          power 1 target D ≤ power 1 target (region 1 target s c)) := by
  sorry

end OMA.S_mo_119318
