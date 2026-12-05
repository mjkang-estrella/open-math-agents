import OMAStatements.S_arxiv_2611_23687

open OMA.S_arxiv_2611_23687
open scoped nonZeroDivisors

namespace OMA.X_arxiv_2611_23687

lemma shift_poly (r : CentralField) (p : Polynomial CentralField) :
    shiftCoeff r (algebraMap _ Coeff p) = algebraMap _ Coeff (Polynomial.taylor r p) := by
  unfold shiftCoeff
  simpa using (RatFunc.liftAlgHom_apply_div
    ((IsScalarTower.toAlgHom CentralField (Polynomial CentralField) Coeff).comp
      (Polynomial.taylorAlgHom r)) _ p 1)

lemma extend {A : Type*} [Ring A] [Nontrivial A] [Algebra CentralField A]
    (φ ψ : Coeff →ₐ[CentralField] A) (M : A)
    (hx : SemiconjBy M (φ RatFunc.X) (ψ RatFunc.X)) (f : Coeff) :
    SemiconjBy M (φ f) (ψ f) := by
  let emb := algebraMap (Polynomial CentralField) Coeff
  have hpoly (p : Polynomial CentralField) : SemiconjBy M (φ (emb p)) (ψ (emb p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using hp.add_right hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow]
      apply SemiconjBy.mul_right _ (hx.pow_right n)
      change SemiconjBy M (φ (algebraMap CentralField Coeff c)) (ψ (algebraMap CentralField Coeff c))
      rw [φ.commutes, ψ.commutes]
      exact (Algebra.commute_algebraMap_left c M).symm
  induction f using RatFunc.induction_on with
  | f p q hq =>
    have hn : emb q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr hq
    let u := Units.mk0 (emb q) hn
    let v := Units.map φ.toMonoidHom u
    let w := Units.map ψ.toMonoidHom u
    have he : SemiconjBy M (v : A) (w : A) := hpoly q
    simpa only [div_eq_mul_inv, map_mul] using
      (hpoly p).mul_right (show SemiconjBy M (φ ((emb q)⁻¹)) (ψ ((emb q)⁻¹)) from he.units_inv_right)

end OMA.X_arxiv_2611_23687

open OMA.X_arxiv_2611_23687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff L bracket n parts _ _ weight f
  subst n
  let b := coeff RatFunc.X
  let prod (l : List ℕ) := (l.reverse.map L).prod
  have gen (m : ℕ) : L m * b = (b - (m:A)) * L m := by
    have h := bracket m
    simp only [map_natCast] at h
    change b * L m - L m * b = (m:A) * L m at h
    rw [sub_mul]
    exact (eq_sub_iff_add_eq).mpr (by rw [← h]; abel)
  have mon (l : List ℕ) : prod l * b = (b - (l.sum : A)) * prod l := by
    induction l with
    | nil => simp [prod]
    | cons m l ih =>
      have cp : prod (m::l) = prod l * L m := by simp [prod]
      rw [cp, mul_assoc, gen, ← mul_assoc, mul_sub, ih, ← (Nat.cast_comm m (prod l))]
      simp only [List.sum_cons, Nat.cast_add]
      noncomm_ring
  have shiftX : shiftCoeff (-(parts.sum : CentralField)) RatFunc.X =
      RatFunc.X + algebraMap CentralField Coeff (-(parts.sum : CentralField)) := by
    rw [← RatFunc.algebraMap_X, shift_poly]
    simp [Polynomial.taylor_X, RatFunc.algebraMap_C]
  apply extend coeff (coeff.comp (shiftCoeff (-(parts.sum : CentralField)))) (prod parts) _ f
  change prod parts * b = coeff (shiftCoeff _ RatFunc.X) * prod parts
  rw [shiftX, map_add, coeff.commutes, map_neg, map_natCast]
  simpa only [sub_eq_add_neg, b] using mon parts
