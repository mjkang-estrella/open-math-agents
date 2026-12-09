import OMAStatements.S_mo_324782

namespace OMA.S_mo_324782

open Matrix
noncomputable section

local instance : LieRing U := LieRing.ofAssociativeRing

private def xMat : G := Matrix.single 0 1 1
private def yMat : G := Matrix.single 1 2 1
private def zMat : G := Matrix.single 0 2 1

private theorem xyMat : ⁅xMat, yMat⁆ = zMat := by
  change xMat * yMat - yMat * xMat = zMat
  simp [xMat, yMat, zMat, show (2 : Fin 3) ≠ 0 by decide]

private theorem xzMat : ⁅xMat, zMat⁆ = 0 := by
  change xMat * zMat - zMat * xMat = 0
  simp [xMat, zMat, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]

private theorem yzMat : ⁅yMat, zMat⁆ = 0 := by
  change yMat * zMat - zMat * yMat = 0
  simp [yMat, zMat, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private abbrev ix := SymmetricAlgebra.ι ℚ G xMat
private abbrev iy := SymmetricAlgebra.ι ℚ G yMat
private abbrev iz := SymmetricAlgebra.ι ℚ G zMat
private abbrev ux := UniversalEnvelopingAlgebra.ι ℚ xMat
private abbrev uy := UniversalEnvelopingAlgebra.ι ℚ yMat
private abbrev uz := UniversalEnvelopingAlgebra.ι ℚ zMat

private theorem xyU : ux * uy - uy * ux = uz := by
  change ⁅ux, uy⁆ = uz
  rw [← LieHom.map_lie, xyMat]

private theorem xzU : ux * uz = uz * ux := by
  apply sub_eq_zero.mp
  change ⁅ux, uz⁆ = 0
  rw [← LieHom.map_lie, xzMat, map_zero]

private theorem yzU : uy * uz = uz * uy := by
  apply sub_eq_zero.mp
  change ⁅uy, uz⁆ = 0
  rw [← LieHom.map_lie, yzMat, map_zero]

private theorem enveloping_identity {A : Type*} [Ring A] (x y z : A)
    (hc : x*y-y*x=z) (hx : x*z=z*x) (hy : y*z=z*y) :
    (x+y)^4 + (x-y)^4 - 2 • x^4 - 2 • y^4 =
      6 • (x^2*y^2 + y^2*x^2 - z^2) := by
  have hYX : y*x=x*y-z := by rw [← hc]; abel
  have hXY : x*y=y*x+z := by rw [← hc]; abel
  have hE : x*y*x*y = x^2*y^2 - x*y*z := calc
    _ = x*(y*x)*y := by noncomm_ring
    _ = x*(x*y-z)*y := by rw [hYX]
    _ = x^2*y^2-x*(z*y) := by noncomm_ring
    _ = x^2*y^2-x*y*z := by rw [← hy]; noncomm_ring
  have hF : y*x*y*x = y^2*x^2 + y*x*z := calc
    _ = y*(x*y)*x := by noncomm_ring
    _ = y*(y*x+z)*x := by rw [hXY]
    _ = y^2*x^2+y*(z*x) := by noncomm_ring
    _ = y^2*x^2+y*x*z := by rw [← hx]; noncomm_ring
  have hG : x*y*y*x = x*y*x*y - x*y*z := calc
    _ = x*y*(y*x) := by noncomm_ring
    _ = x*y*(x*y-z) := by rw [hYX]
    _ = _ := by noncomm_ring
  have hH : y*x*x*y = y*x*y*x + y*x*z := calc
    _ = y*x*(x*y) := by noncomm_ring
    _ = y*x*(y*x+z) := by rw [hXY]
    _ = _ := by noncomm_ring
  calc
    _ = 2 • (x^2*y^2 + y^2*x^2 + x*y*x*y + y*x*y*x + x*y*y*x + y*x*x*y) := by
      noncomm_ring
    _ = 6 • (x^2*y^2 + y^2*x^2 - (x*y-y*x) * z) := by
      rw [hG, hH, hE, hF]
      noncomm_ring
    _ = _ := by simp only [hc, pow_two]

private theorem symmetric_product (sym : S ≃ₗ[ℚ] U) (h : Symmetrizes sym) :
    sym.symm (ux^2*uy^2 + uy^2*ux^2) = 2 • (ix^2*iy^2) + iz^2 := by
  have hp : 12 • (ix^2*iy^2) = (ix+iy)^4 + (ix-iy)^4 - 2 • ix^4 - 2 • iy^4 := by ring
  have hsadd : sym ((ix+iy)^4) = (ux+uy)^4 := by simpa only [map_add] using h (xMat+yMat) 4
  have hssub : sym ((ix-iy)^4) = (ux-uy)^4 := by simpa only [map_sub] using h (xMat-yMat) 4
  have hh := congrArg sym hp
  simp only [map_nsmul, map_sub, map_add, hsadd, hssub, h xMat, h yMat] at hh
  rw [enveloping_identity _ _ _ xyU xzU yzU] at hh
  have hh' : (6 : ℚ) • (2 • sym (ix^2*iy^2)) =
      (6 : ℚ) • (ux^2*uy^2 + uy^2*ux^2 - uz^2) := by
    rw [show (6 : ℚ) = ((6 : ℕ) : ℚ) by norm_num]
    simpa only [Nat.cast_smul_eq_nsmul, ← mul_nsmul] using hh
  have he := smul_right_injective U (by norm_num : (6 : ℚ) ≠ 0) hh'
  apply sym.injective
  rw [LinearEquiv.apply_symm_apply, map_add, map_nsmul, h zMat, he, sub_add_cancel]

private theorem vanishes_on_symmetric_pair (sym : S ≃ₗ[ℚ] U) (a b : U) :
    hkrTwo sym 1 a b + hkrTwo sym 1 b a = 0 := by
  unfold hkrTwo
  let da := KaehlerDifferential.D ℚ S (sym.symm a)
  let db := KaehlerDifferential.D ℚ S (sym.symm b)
  have he : (![db, da] : Fin 2 → OneForms) = ![da, db] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  change (1 / 2 : ℚ) • (sym.symm 1 • exteriorPower.ιMulti S 2 ![da, db]) +
    (1 / 2 : ℚ) • (sym.symm 1 • exteriorPower.ιMulti S 2 ![db, da]) = 0
  rw [he, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem dzsq_nonzero : KaehlerDifferential.D ℚ S (iz^2) ≠ 0 := by
  let P := MvPolynomial Unit ℚ
  let l : G →ₗ[ℚ] P :=
    (LinearMap.toSpanSingleton ℚ P (MvPolynomial.X ())).comp (Matrix.entryLinearMap ℚ ℚ 0 2)
  let f := SymmetricAlgebra.lift l
  letI : Algebra S P := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ S P := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let der : Derivation ℚ S P := (MvPolynomial.pderiv ()).compAlgebraMap S
  have hz : f iz = MvPolynomial.X () := by
    simp only [f, iz, SymmetricAlgebra.lift_ι_apply, l, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    change zMat 0 2 • MvPolynomial.X () = MvPolynomial.X ()
    simp [zMat]
  intro hzero
  have he := congrArg (Derivation.liftKaehlerDifferential der) hzero
  rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at he
  change MvPolynomial.pderiv () (f (iz^2)) = 0 at he
  rw [map_pow, hz, pow_two, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul,
    mul_one] at he
  have h := congrArg (MvPolynomial.eval (fun _ : Unit => (1 : ℚ))) he
  norm_num at h

end
end OMA.S_mo_324782

open OMA.S_mo_324782

theorem OMA.solution : type_of% @OMA.S_mo_324782.main := by
  intro sym hsym
  rintro ⟨d, hd⟩
  have hinv (v : G) (n : ℕ) :
      sym.symm ((UniversalEnvelopingAlgebra.ι ℚ v)^n) =
        (SymmetricAlgebra.ι ℚ G v)^n := by
    rw [← hsym v n, LinearEquiv.symm_apply_apply]
  have hOne : sym.symm 1 = 1 := by simpa only [pow_zero] using hinv zMat 0
  have h := congrArg₂ (· + ·) (hd 1 (ux^2) (uy^2)) (hd 1 (uy^2) (ux^2))
  rw [← map_add, vanishes_on_symmetric_pair, map_zero] at h
  simp only [one_mul, mul_one, hkrOne, hinv xMat, hinv yMat, hOne, one_smul] at h
  let D := KaehlerDifferential.D ℚ S
  have hp := congrArg D (symmetric_product sym hsym)
  simp only [map_add, Derivation.leibniz, two_nsmul] at hp
  let a := ix^2 • D (iy^2)
  let b := iy^2 • D (ix^2)
  let f := D (sym.symm (ux^2*uy^2))
  let g := D (sym.symm (uy^2*ux^2))
  change 0 = a - f + b + (b - g + a) at h
  change f + g = a + b + (a + b) + D (iz^2) at hp
  have he : D (iz^2) = 0 := calc
    D (iz^2) = (f + g) - (a + b + (a + b)) := by rw [hp]; abel
    _ = -(a - f + b + (b - g + a)) := by abel
    _ = 0 := by rw [← h, neg_zero]
  exact dzsq_nonzero he
