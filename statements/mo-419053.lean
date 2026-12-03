import Mathlib

/-!
https://mathoverflow.net/questions/419053 asks for the weighted square
integral estimate for the Fourier extension of square-integrable data
on a Euclidean sphere. The ambient dimension is d+1 and may be any
positive integer. Coordinate vectors in frequency space carry product
Lebesgue measure.

We write the surface integral in graph coordinates. On each of the two
i-hemispheres insert the signed height h = sqrt(1-|u|²) at coordinate i.
The surface area element is du/h. Partition unity with the squared
coordinates, whose sum on the sphere is one. The resulting area
element of each piece is h du. Thus datum below is sqrt(h) times the
pullback of the function: its ordinary squared L² mass is the patch
contribution to the surface norm. The square root convention sets
the density to zero outside the ball. Values of f off the sphere
therefore have no effect.

In a patch the normal frequency contributes a scalar phase and the
remaining coordinates give Mathlib's tangential Fourier integral with
its standard negative 2π convention. Summing the pieces gives the
Fourier transform of f times surface measure. Extended nonnegative
integrals express the bound without an integrability presupposition
on its left. Dapao Zhang answered on MathOverflow by using Plancherel
in local sphere charts.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_419053
open MeasureTheory
open scoped FourierTransform ENNReal

abbrev Tang (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Ambient (d : ℕ) := Fin (d+1) → ℝ
abbrev Patch (d : ℕ) := Fin (d+1) × Bool

noncomputable def height {d} (u : Tang d) : ℝ := Real.sqrt (1-‖u‖^2)
noncomputable def signedHeight {d} (c : Patch d) (u : Tang d) :=
  if c.2 then height u else -height u
noncomputable def point {d} (c : Patch d) (u : Tang d) : Ambient d :=
  c.1.insertNth (signedHeight c u) (WithLp.ofLp u)
noncomputable def datum {d} (f : Ambient d → ℂ) (c : Patch d) (u : Tang d) : ℂ :=
  Real.sqrt (height u) • f (point c u)
noncomputable def modulated {d} (f : Ambient d → ℂ) (c : Patch d) (t : ℝ) (u : Tang d) : ℂ :=
  Real.fourierChar (-(t*signedHeight c u)) • (Real.sqrt (height u) • datum f c u)
noncomputable def patchFourier {d} (f : Ambient d → ℂ) (c : Patch d) (ξ : Ambient d) : ℂ :=
  𝓕 (modulated f c (ξ c.1)) (WithLp.toLp 2 (c.1.removeNth ξ))

theorem main : ∀ (d : ℕ) (s : ℝ), 1/2 < s → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ f : Ambient d → ℂ, (∀ c, MemLp (datum f c) 2) →
    (∫⁻ ξ : Ambient d, ‖∑ c : Patch d, patchFourier f c ξ‖ₑ^2 *
      ENNReal.ofReal ((1 + ∑ i, (ξ i)^2)^(-s))) ≤
    C * ∑ c : Patch d, ∫⁻ u, ‖datum f c u‖ₑ^2 := by
  sorry

end OMA.S_mo_419053
