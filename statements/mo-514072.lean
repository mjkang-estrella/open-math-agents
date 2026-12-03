import Mathlib

/-!
# The finite different factors in Tate's equation

Source: https://mathoverflow.net/questions/514072
Credit: @mjkang-estrella

Finite places are nonzero prime ideals of the ring of integers. The local
different is represented by the corresponding prime-power component of the
global different. The finite set S below consists of the excluded finite
places. An ideal character extending the unramified prime values can be given
arbitrary nonzero values at the excluded primes, which cancel in the quotient.
The theorem evaluates the product outside S in terms of the field discriminant,
the character of the different, and the factors at S. It specializes to the
unit local ideals over the rationals and the classical zeta functional equation
at its ordinary nonsingular arguments. The question has no MathOverflow answer.
-/

namespace OMA.S_mo_514072

open NumberField IsDedekindDomain Complex

abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

noncomputable def localDifferent {K : Type*} [Field K] [NumberField K] (v : Place K) :=
  v.maxPowDividing (differentIdeal ℤ (𝓞 K))

noncomputable def finiteFactor {K : Type*} [Field K] [NumberField K]
    (χ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) (v : Place K) : ℂ :=
  (Ideal.absNorm (localDifferent v) : ℂ) ^ (s-1/2) * (χ (localDifferent v))⁻¹

theorem main :
    (∀ (K : Type*) [Field K] [NumberField K] (S : Finset (Place K))
      (χ : Ideal (𝓞 K) →*₀ ℂ), (∀ I ≠ 0, χ I ≠ 0) → ∀ s : ℂ,
      HasProd (fun v : {v : Place K // v ∉ S} => finiteFactor χ s v.1)
        (((discr K).natAbs : ℂ) ^ (s-1/2) * (χ (differentIdeal ℤ (𝓞 K)))⁻¹ /
          ∏ v ∈ S, finiteFactor χ s v)) ∧
    (∀ v : Place ℚ, localDifferent v = 1) ∧
    (∀ s : ℂ, HasProd (fun v : Place ℚ =>
      (Ideal.absNorm (localDifferent v) : ℂ) ^ (s-1/2)) 1) ∧
    ∀ s : ℂ, (∀ n : ℕ, s ≠ -n) → s ≠ 1 →
      riemannZeta (1-s) = (2 : ℂ)^(1-s) * (Real.pi : ℂ)^(-s) *
        cos (Real.pi*s/2) * Gamma s * riemannZeta s := by
  sorry

end OMA.S_mo_514072
