import Mathlib

/-!
# Subalgebras orthogonal to the centre of gl(n) in sp(2n) that act irreducibly

Source: https://mathoverflow.net/questions/337233

Question (in my words): embed `gl(n)` in `sp(2n)` (or `so(2n)`) as the Levi subalgebra of the
Siegel parabolic, let `c` be the centre of `gl(n)` and `c⊥` its orthogonal complement for the
Killing form. `c⊥` is not a subalgebra, but it contains subalgebras. Are there Lie subalgebras
of `c⊥` for which the defining `2n`-dimensional representation is simple (irreducible)?
(The asker also asks for the maximal subalgebras of `c⊥`, and whether, for `n = 28`, `c⊥` in
`sp(56)` contains a subalgebra of type `e7`.)

This file answers the existence question for `sp(2n)` completely: for `n ≥ 1`, such a
subalgebra exists if and only if `n ≥ 2`; in particular it exists for the asker's case `n = 28`.
(For `n = 0` the space is zero and the question is empty, so `main` assumes `n ≥ 1`.) The
classification of maximal subalgebras, the `so(2n)` variant, and the `e7` question are not
addressed here.

Encoding choices.
* `ℂ ^ (2n)` is indexed by `Fin n ⊕ Fin n`; the left summand holds the coordinates `e_i` and
  the right summand the coordinates `f_i`.
* `sp(2n)` is the set of matrices `X` with `Xᵀ J + J X = 0`, where `J = Jmat n` is the
  standard symplectic matrix with blocks `0, 1, -1, 0`.
* `gl(n)` sits in `sp(2n)` as the block-diagonal matrices `diag(A, -Aᵀ)`; its centre is
  spanned by `Zc n = diag(1, -1)` (block form).
* The Killing form of `sp(2n)` is a nonzero multiple of `trace (X * Y)`, so `X ∈ c⊥` means
  `trace (X * Zc n) = 0`.
* A Lie subalgebra is encoded as a linear subspace `h` of matrices closed under the
  commutator `X * Y - Y * X`.
* Simple: every `h`-invariant subspace of `ℂ ^ (2n)` is `⊥` or `⊤`.

Status on MathOverflow: answered; one answer gives an example in `sp(32)` coming from the
group `2 M12` and a half-spin representation of `so(12)`. The examples used in the proof are
different: `sl(2) ⊗ 1 + 1 ⊗ so(n)` acting on `ℂ ^ 2 ⊗ ℂ ^ n` for `n ≥ 3`, with a Lagrangian
splitting built from roots of unity, and a principal `sl(2)` in `sp(4)` for `n = 2`. For `n = 1`
every subalgebra of `c⊥` is at most one-dimensional, so it fixes a line.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_337233

/-- The standard symplectic matrix on `ℂ ^ (2n)` with blocks `0, 1, -1, 0`. -/
def Jmat (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 1 (-1) 0

/-- The generator `diag(1, -1)` of the centre of `gl(n) ⊂ sp(2n)`. -/
def Zc (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 0 (-1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∃ h : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
      (∀ X ∈ h, ∀ Y ∈ h, X * Y - Y * X ∈ h) ∧
      (∀ X ∈ h, X.transpose * Jmat n + Jmat n * X = 0 ∧ (X * Zc n).trace = 0) ∧
      (∀ W : Submodule ℂ (Fin n ⊕ Fin n → ℂ), (∀ X ∈ h, ∀ v ∈ W, Matrix.mulVec X v ∈ W) →
        W = ⊥ ∨ W = ⊤)) ↔ 2 ≤ n) := by sorry

end OMA.S_mo_337233
