import Mathlib

/-!
https://mathoverflow.net/questions/17846 asks whether the inertia exact
sequences split for complete discretely valued fields of arbitrary perfect
residue field. We answer the tame sequence, using the usual presentation
of the maximal tame extension T as the compositum of the maximal unramified
extension U and a compatible tower of prime-to-residue-characteristic roots
of a uniformizer. The degrees run through a cofinal divisibility chain.
The ring R is the discrete valuation ring of U, in which the original
uniformizer is still prime. No projectivity of the residue Galois group is
required. The restriction in the Krull topology has a continuous
homomorphic section fixing the chosen roots. MathOverflow answer 86832
cites Kuhlmann, Pank and Roquette for tame splitting.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_17846
open IntermediateField

def tame (p n : ℕ) : Prop := 0 < n ∧ (p = 0 ∨ Nat.Coprime p n)

theorem main : ∀ (K T : Type*) [Field K] [Field T] [Algebra K T] [IsGalois K T]
    (U : IntermediateField K T) [IsGalois K U]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R U] [IsFractionRing R U] (π : K) (v : R), Prime v →
    algebraMap R U v = algebraMap K U π →
    ∀ (d : ℕ → ℕ) (b : ℕ → T),
    (∀ n, tame (ringChar (IsLocalRing.ResidueField R)) (d n)) →
    (∀ m, tame (ringChar (IsLocalRing.ResidueField R)) m → ∃ n, m ∣ d n) →
    (∀ n, b n ^ d n = algebraMap K T π) →
    (∀ n, ∃ q : ℕ, b (n+1)^q = b n) →
    U ⊔ (⨆ n, IntermediateField.adjoin K {b n}) = ⊤ →
    ∃ s : (U ≃ₐ[K] U) →* (T ≃ₐ[K] T), Continuous s ∧
      (∀ σ, (s σ).restrictNormal U = σ) ∧ ∀ σ n, s σ (b n) = b n := by
  sorry

end OMA.S_mo_17846
