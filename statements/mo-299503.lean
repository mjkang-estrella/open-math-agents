import Mathlib

/-!
# Atomic range of a normal completely positive idempotent

Source: https://mathoverflow.net/questions/299503
Credit: @mjkang-estrella

The question asks whether a normal completely positive contractive projection on
the bounded operators of a Hilbert space has type I range when the range is a
von Neumann factor, and proposes atomicity for a general von Neumann range.
The Kraus expansion in the question is written on matrix coefficients, with
the Kraus operators below denoting the adjoints of the displayed operators.
A factor has scalar center and is of type I precisely when it has a nonzero
minimal projection. Atomicity means that every nonzero projection dominates
a minimal one. For orthogonal projections, p q = q means q is below p.
Nik Weaver answered the question on MathOverflow by citing Blackadar's theorem.
-/

namespace OMA.S_mo_299503

open scoped CStarAlgebra

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Minimal (M : VonNeumannAlgebra H) (q : Op H) : Prop :=
  q ∈ M ∧ IsStarProjection q ∧ q ≠ 0 ∧
  ∀ r ∈ M, IsStarProjection r → q * r = r → r = 0 ∨ r = q

def Factor (M : VonNeumannAlgebra H) : Prop :=
  ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : Op H)

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (M : VonNeumannAlgebra H) (L : Op H →CP Op H),
    (∀ a, ‖L a‖ ≤ ‖a‖) → (∀ a, L (L a) = L a) → Set.range L = (M : Set (Op H)) →
    (∃ K : ℕ → Op H, ∀ (a : Op H) (x y : H),
      HasSum (fun i => inner ℂ (K i x) (a (K i y))) (inner ℂ x (L a y))) →
    (Factor M → ∃ q, Minimal M q) ∧
    ∀ p ∈ M, IsStarProjection p → p ≠ 0 → ∃ q, Minimal M q ∧ p * q = q := by
  sorry

end OMA.S_mo_299503
