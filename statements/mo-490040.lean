import Mathlib

/-!
For https://mathoverflow.net/questions/490040 compute the angular term
of the Euclidean Laplacian on Hermitian matrices in spectral coordinates
at a simple spectrum. The Euclidean metric is the usual trace metric;
its volume Jacobian in the eigenvalues is the squared Vandermonde. Its
radial logarithmic derivative gives the drift displayed in the formula.

A unitary matrix supplies the eigenvector columns. Diagonal projectors
have unit length and the real and imaginary off-diagonal directions
have squared length two. Accordingly flatLap is the trace of the real
Hessian in this orthogonal frame. A smooth ambient test function is
restricted to Hermitian directions; any smooth function on Hermitian
matrices extends by composing with the Hermitian-part projection.

The angular derivatives rotate the two indicated eigenvectors while
keeping their eigenvalues fixed. Replacing the first vector by
cos(t) times the first plus phase times sin(t) times the second,
with its orthogonal companion rotated simultaneously, changes the
matrix by the eigenvalue gap times the change of the first projector.
The phases one and i give the two real angular directions.
Carlo Beenakker answered on MathOverflow by referring to a group
Laplacian formula. The expression below exhibits the gap weights.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_490040
open Matrix Complex
open scoped Matrix.Norms.Elementwise ComplexConjugate

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def outer {n : ℕ} (u v : Fin n → ℂ) : Mat n := fun i j => u i * conj (v j)

def col {n : ℕ} (U : Mat n) (i : Fin n) := fun k => U k i

def proj {n : ℕ} (U : Mat n) (i : Fin n) := outer (col U i) (col U i)

noncomputable def off {n : ℕ} (U : Mat n) (i j : Fin n) (z : ℂ) : Mat n :=
  z • outer (col U j) (col U i) + conj z • outer (col U i) (col U j)

noncomputable def center {n : ℕ} (U : Mat n) (v : Fin n → ℝ) : Mat n := ∑ i, v i • proj U i

noncomputable def hess {n : ℕ} (f : Mat n → ℝ) (A h : Mat n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) A h h

noncomputable def flatLap {n : ℕ} (f : Mat n → ℝ) (U A : Mat n) :=
  (∑ i, hess f A (proj U i)) + ∑ i, ∑ j ∈ Finset.Ioi i,
    (hess f A (off U i j 1)+hess f A (off U i j I))/2

noncomputable def turn {n : ℕ} (U A : Mat n) (gap : ℝ) (i j : Fin n) (z : ℂ) (t : ℝ) : Mat n :=
  let w := fun k => (Real.cos t : ℂ)*U k i + z*(Real.sin t : ℂ)*U k j
  A + gap • (outer w w - proj U i)

noncomputable def angular {n : ℕ} (f : Mat n → ℝ) (U A : Mat n) (gap : ℝ) (i j : Fin n) (z : ℂ) :=
  deriv (deriv (fun t => f (turn U A gap i j z t))) 0

theorem main : ∀ (n : ℕ) (U : unitaryGroup (Fin n) ℂ) (v : Fin n → ℝ),
    Function.Injective v → ∀ f : Mat n → ℝ, ContDiff ℝ 2 f →
    let A := center U.val v
    let radial := fun i => fderiv ℝ f A (proj U.val i)
    flatLap f U.val A = (∑ i, hess f A (proj U.val i)) + ∑ i, ∑ j ∈ Finset.Ioi i,
      let gap := v i-v j
      2*(radial i-radial j)/gap +
        (angular f U.val A gap i j 1 + angular f U.val A gap i j I)/(2*gap^2) := by
  sorry

end OMA.S_mo_490040

