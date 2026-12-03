import Mathlib

/-!
https://mathoverflow.net/questions/385928 proposes a base change formula for the
dual module of Kähler differentials of a Weil restriction. The universal map into
the tensor product represents the stated functor when postcomposition gives a
bijection for every test algebra. The dual of the differential module is identified
with the module of derivations into the algebra itself. The extended dual uses the
universal map for its scalar extension and the left tensor inclusion for restriction
of scalars. Both algebras are commutative, the input is finitely presented, and the
coefficient algebra is finite free. There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_385928

open scoped TensorProduct

def represents {k A K B : Type} [CommRing k] [CommRing A] [CommRing K] [CommRing B]
    [Algebra k A] [Algebra k K] [Algebra k B] (u : A →ₐ[k] B ⊗[k] K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R], Function.Bijective (fun g : B →ₐ[k] R =>
    (Algebra.TensorProduct.map g (AlgHom.id k K)).comp u)

def formula {k A K B : Type} [CommRing k] [CommRing A] [CommRing K] [CommRing B]
    [Algebra k A] [Algebra k K] [Algebra k B] (u : A →ₐ[k] B ⊗[k] K) : Prop :=
  letI := u.toRingHom.toAlgebra
  Nonempty (Derivation k B B ≃ₗ[B] ((B ⊗[k] K) ⊗[A] Derivation k A A))

theorem main : ∀ (k A K B : Type) [CommRing k] [CommRing A] [CommRing K] [CommRing B]
    [Algebra k A] [Algebra k K] [Algebra k B], Algebra.FinitePresentation k A →
    Module.Free k K → Module.Finite k K → ∀ u : A →ₐ[k] B ⊗[k] K,
    represents u → formula u := by
  sorry

end OMA.S_mo_385928
