import Mathlib

/-!
For https://mathoverflow.net/questions/209065 compute the variation of
each Dirichlet eigenvalue of the one-dimensional real Schrödinger
operator when either endpoint moves. We use the classical regular
problem with continuous real potential, presented by its normalized
shooting solutions. At the fixed endpoint c the solution starts at
zero with derivative one. Its value and spatial derivative depend
continuously on position and energy, as in the ordinary initial-value
problem. No energy derivative or eigenvalue branch is part of the data.
The eigenvalues at the moving endpoint z are precisely the energies
where the solution vanishes there, by uniqueness and scaling of the
initial-value problem. The local graph describes the continuation of
each individual eigenvalue. The integral from c to z is oriented, so
the same formula gives a negative right endpoint derivative and a
positive left endpoint derivative.
Keith McClary discussed rescaling a symmetric interval on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_209065

open Filter
open scoped Topology

structure Shooting (V : ℝ → ℝ) (c : ℝ) where
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  cu : Continuous (Function.uncurry u)
  cv : Continuous (Function.uncurry v)
  initial : ∀ e, u c e = 0 ∧ v c e = 1
  ode : ∀ x e, HasDerivAt (fun t => u t e) (v x e) x ∧
    HasDerivAt (fun t => v t e) ((V x - e) * u x e) x

theorem main : ∀ (V : ℝ → ℝ), Continuous V → ∀ (c : ℝ) (S : Shooting V c)
    (z e : ℝ), z ≠ c → S.u z e = 0 →
    ∃ E : ℝ → ℝ, E z = e ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (z, e), S.u p.1 p.2 = 0 ↔ E p.1 = p.2) ∧
      HasDerivAt E (-(S.v z e ^ 2) / (∫ t in c..z, S.u t e ^ 2)) z := by sorry

end OMA.S_mo_209065
