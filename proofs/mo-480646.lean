import OMAStatements.S_mo_480646

open OMA.S_mo_480646 MvPolynomial

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480646.main := by
  intro n k hn _ hinj
  classical
  let hN : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hN⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h => by
    have he := congrArg Fin.val h
    simp [i₀, i₁] at he
  let A := MvPolynomial (Fin n) ℂ
  have raw (P : A) : rawTableauMap hN P = (X i₀) ^ 2 * ∑ i, pderiv i P := by
    induction P using MvPolynomial.induction_on' with
    | monomial T c =>
      by_cases hc : c = 0
      · simp [hc]
      · have hraw : rawTableauMap hN (monomial T c) = c • tableauStep hN T := by
          change (∑ S ∈ (monomial T c).support, (monomial T c).coeff S • tableauStep hN S) = _
          simp [support_monomial, hc]
        rw [hraw]
        simp only [tableauStep, Finset.mul_sum, Finset.smul_sum, pderiv_monomial]
        apply Finset.sum_congr rfl
        intro i _
        simp only [smul_mul_assoc, smul_smul, smul_monomial, mul_one]
        simp [i₀, X, pow_two, monomial_mul, smul_monomial, add_assoc, add_comm]
    | add P Q hp hq =>
      simp only [map_add, hp, hq, Finset.sum_add_distrib, mul_add]
  let L : A := X i₀ - X i₁
  have hL : L ≠ 0 := sub_ne_zero.mpr (fun h => hne (MvPolynomial.X_injective h))
  have hhom : (L ^ k).IsHomogeneous k := by
    have h : L.IsHomogeneous 1 := (isHomogeneous_X ℂ i₀).sub (isHomogeneous_X ℂ i₁)
    simpa only [one_mul] using h.pow k
  let P : homogeneousSubmodule (Fin n) ℂ k := ⟨L ^ k, (mem_homogeneousSubmodule _ _).mpr hhom⟩
  have hsum : ∑ i : Fin n, pderiv i (L ^ k) = 0 := by
    have hX (i : Fin n) : (∑ j : Fin n, pderiv j (X i : A)) = 1 := by
      rw [Finset.sum_eq_single i]
      · exact pderiv_X_self _
      · exact fun j _ hj => pderiv_X_of_ne hj.symm
      · simp
    have h : (∑ i : Fin n, pderiv i L) = 0 := by
      simp only [L, map_sub, Finset.sum_sub_distrib, hX, sub_self]
    calc
      _ = ∑ i : Fin n, (k : A) * L ^ (k - 1) * pderiv i L :=
        Finset.sum_congr rfl (fun i _ => pderiv_pow (i := i) (f := L) (n := k))
      _ = _ := by rw [← Finset.mul_sum, h, mul_zero]
  have hzero : tableauMap n k hN P = 0 := by
    apply Subtype.ext
    change rawTableauMap hN (L ^ k) = 0
    rw [raw, hsum, mul_zero]
  have he : P = 0 := hinj (hzero.trans (map_zero _).symm)
  exact pow_ne_zero k hL (congrArg Subtype.val he)
