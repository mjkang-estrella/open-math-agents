import Mathlib

/-!
https://mathoverflow.net/questions/286457 asks how to recover the ternary
ideal norm form from the two integral matrices in Bhargava's parametrization.
The row ideal has normalized norm N(u)/N(I). In a normal order basis
(1,ω,θ), the matrices P and Q have as columns the oriented bases of I
and its balanced partner. Thus det P is the oriented ideal norm and the
two determinants multiply to one. The matrices S and T extract the θ and
ω coefficients of a product in the normal basis. Changing the two input
bases gives the pair A,B. The displayed multiplication matrices record
the normal cubic order's multiplication table. The answer rowForm is a
single ternary cubic determinant using only A,B and the variables. Its
operations are integral, and transposing the input pair gives the partner's
form. The MathOverflow question had no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_286457

abbrev M (R : Type*) := Matrix (Fin 3) (Fin 3) R

def S (a c : ℚ) : M ℚ := !![0,0,1; 0,-a,0; 1,0,-c]
def T (b d : ℚ) : M ℚ := !![0,1,0; 1,b,0; 0,0,d]

def omega (a b c d : ℚ) : M ℚ := !![0,-(a*c),-(a*d); 1,b,0; 0,-a,0]
def theta (a b c d : ℚ) : M ℚ := !![0,-(a*d),-(b*d); 0,0,d; 1,0,-c]

def cols {R : Type*} (x y z : Fin 3 → R) : M R :=
  Matrix.of fun i j => ![x i, y i, z i] j

def rowForm {R : Type*} [CommRing R] (A B : M R) (x : Fin 3 → R) : R :=
  (cols x ((-(A.transpose.adjugate * B.transpose)).mulVec x)
    ((-(B.transpose.adjugate * A.transpose)).mulVec x)).det

theorem main : ∀ (K : Type*) [Field K] [Algebra ℚ K] (e : Module.Basis (Fin 3) ℚ K)
    (a b c d : ℚ) (P Q : M ℚ) (A B : M ℤ), e 0 = 1 →
    Algebra.leftMulMatrix e (e 1) = omega a b c d →
    Algebra.leftMulMatrix e (e 2) = theta a b c d →
    P.det * Q.det = 1 →
    A.map (Int.castRingHom ℚ) = P.transpose * S a c * Q →
    B.map (Int.castRingHom ℚ) = P.transpose * T b d * Q →
    ∀ x : Fin 3 → ℤ, ((rowForm A B x : ℤ) : ℚ) =
      Algebra.norm ℚ (e.equivFun.symm (P.mulVec fun i => (x i : ℚ))) / P.det := by
  sorry

end OMA.S_mo_286457
