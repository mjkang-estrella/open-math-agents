import Mathlib

/-!
https://mathoverflow.net/questions/286486 asks if the global dimension of
a finite-dimensional algebra equals the injective dimension of its Jacobson
radical. We use left modules throughout and the algebra need not be
commutative or split over its ground field. Equality is stated by testing
every nonnegative integral upper bound, including the possibility that
both dimensions are infinite. This uses the convention under which the
zero module has injective dimension zero for the semisimple case. Global
dimension is bounded by n exactly when every left module has injective
dimension at most n.

The question reports an affirmative result of Xiao-Wu Chen, Srikanth
Iyengar, and the questioner for semiperfect noetherian rings.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_286486
open CategoryTheory

universe u

theorem main : ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (n : ℕ), HasInjectiveDimensionLE (ModuleCat.of A (Ring.jacobson A)) n ↔
      ∀ M : ModuleCat.{u} A, HasInjectiveDimensionLE M n := by
  sorry

end OMA.S_mo_286486
