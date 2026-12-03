import OMAStatements.S_mo_12310
import Mathlib

open Finset Polynomial

namespace OMA.X_mo_12310

private theorem signed_coeff {R : Type} [DecidableEq R] (s : Finset R) (d : R → ℕ) (k : ℕ) :
    coeff (∏ j ∈ s, (1 + C ((-1 : ℤ) ^ d j) * X)) k =
      ∑ T ∈ s.powersetCard k, (-1 : ℤ) ^ ∑ j ∈ T, d j := by
  classical
  rw [Finset.prod_one_add,finsetSum_coeff]
  have hprod (T : Finset R) :
      (∏ j ∈ T, C ((-1 : ℤ) ^ d j) * X) =
        C ((-1 : ℤ) ^ ∑ j ∈ T, d j) * X ^ T.card := by
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum,prod_const]
  simp_rw [hprod, coeff_C_mul_X_pow]
  have hfilter : s.powerset.filter (fun T => k = T.card) = s.powersetCard k := by
    ext T
    simp [mem_powersetCard,eq_comm]
  rw [← sum_filter,hfilter]

private theorem product_by_parity {R : Type} [DecidableEq R] (s : Finset R) (d : R → ℕ) :
    (∏ j ∈ s, (1 + C ((-1 : ℤ) ^ d j) * X)) =
      (1-X) ^ (s.filter (fun j => d j % 2 = 1)).card *
        (1+X) ^ (s.card - (s.filter (fun j => d j % 2 = 1)).card) := by
  let p (j : R) := d j % 2 = 1
  let f (j : R) : ℤ[X] := 1 + C ((-1 : ℤ)^d j)*X
  have hfodd (j) (hj : j ∈ s.filter p) : f j = 1-X := by
    have h := (mem_filter.mp hj).2
    dsimp [p] at h
    simp [f,neg_one_pow_eq_pow_mod_two (d j),h,sub_eq_add_neg]
  have hfeven (j) (hj : j ∈ s.filter fun x => ¬ p x) : f j = 1+X := by
    have h := (mem_filter.mp hj).2
    dsimp [p] at h
    have he : d j % 2 = 0 := by omega
    simp [f,neg_one_pow_eq_pow_mod_two (d j),he]
  have hcard : (s.filter fun x => ¬ p x).card = s.card - (s.filter p).card := by
    have h := card_filter_add_card_filter_not (s := s) p
    omega
  change ∏ j ∈ s, f j = _
  rw [← prod_filter_mul_prod_filter_not s p f,prod_eq_pow_card hfodd,
    prod_eq_pow_card hfeven,hcard]

private theorem parity_count {R : Type} [DecidableEq R] (s : Finset R) (d : R → ℕ) (k : ℕ) :
    2 * ((s.powersetCard k).filter (fun T => (∑ j ∈ T, d j) % 2 = 1)).card =
      (s.card.choose k : ℤ) - ∑ T ∈ s.powersetCard k, (-1 : ℤ) ^ ∑ j ∈ T, d j := by
  let A := s.powersetCard k
  let p (T : Finset R) := (∑ j ∈ T, d j) % 2 = 1
  have hpt (T : Finset R) :
      2 * (if p T then (1 : ℤ) else 0) + (-1 : ℤ) ^ ∑ j ∈ T, d j = 1 := by
    rw [neg_one_pow_eq_pow_mod_two]
    by_cases h : p T
    · have hm : (∑ j ∈ T, d j) % 2 = 1 := h
      norm_num [h,hm]
    · have hm : (∑ j ∈ T, d j) % 2 = 0 := by dsimp [p] at h; omega
      norm_num [h,hm]
  have hs := sum_congr (s₁ := A) rfl (fun T _ => hpt T)
  rw [sum_add_distrib,← mul_sum,← sum_filter] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one,A,card_powersetCard] at hs
  change 2 * ((A.filter p).card : ℤ) =
    (s.card.choose k : ℤ) - ∑ T ∈ A, (-1 : ℤ)^∑ j ∈ T,d j
  exact eq_sub_of_add_eq hs

end OMA.X_mo_12310

open OMA.X_mo_12310 OMA.S_mo_12310 in
theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  dsimp
  let s : Finset R := univ
  let d := degreeInto adj S
  let k := m - S.card
  have hpoly := product_by_parity s d
  have hcoeff := congrArg (fun P : ℤ[X] => coeff P k) hpoly
  rw [signed_coeff] at hcoeff
  have hc := parity_count s d k
  rw [hcoeff] at hc
  simpa [s,d,k,oddCount,oddColumns] using hc
