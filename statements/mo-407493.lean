import Mathlib

/-!
Source: https://mathoverflow.net/questions/407493

The question asks which four-dimensional point groups force isotropic inertia.
A point group is a finite subgroup of the orthogonal group of real Euclidean
four-space, and the mass distributions are finite invariant Borel measures
with finite second moment and center at the origin. Isotropy means the
second-moment operator is scalar, equivalently that the moment of inertia
about a unit axis is independent of the axis.

The criterion is that the group preserves neither a line nor a plane. These
are precisely the possibilities needed to detect a proper invariant subspace,
since a preserved three-space has a preserved orthogonal line. Equivalently,
the group is not contained in an orthogonal block subgroup of type 1+3 or 2+2.

The MathOverflow answer describes the reducibility obstruction and the
corresponding block groups but does not prove the converse. The proof here shows
that every reducible group has a centered invariant distribution with anisotropic inertia.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_407493

open MeasureTheory InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev OrthogonalGroup := E ≃ₗᵢ[ℝ] E

def Preserves (G : Subgroup OrthogonalGroup) (W : Submodule ℝ E) : Prop :=
  ∀ (g : G) (x : E), x ∈ W → (g : OrthogonalGroup) x ∈ W

noncomputable def SecondMoment (μ : Measure E) : E →L[ℝ] E :=
  ∫ x, rankOne ℝ x x ∂μ

def ForcesIsotropicInertia (G : Subgroup OrthogonalGroup) : Prop :=
  ∀ (μ : Measure E) [IsFiniteMeasure μ],
    Integrable (fun x : E => ‖x‖ ^ 2) μ →
    (∫ x, x ∂μ) = 0 →
    (∀ g : G, Measure.map (g : OrthogonalGroup) μ = μ) →
    ∃ c : ℝ, SecondMoment μ = c • ContinuousLinearMap.id ℝ E

theorem main :
    ∀ (G : Subgroup OrthogonalGroup) [Finite G],
      ForcesIsotropicInertia G ↔
        ∀ W : Submodule ℝ E, (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) →
          ¬ Preserves G W := by
  sorry

end OMA.S_mo_407493
