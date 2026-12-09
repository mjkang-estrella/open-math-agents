import OMAStatements.S_mo_405692

open Polynomial
open OMA.S_mo_405692

private theorem naturalPellAbove (x : ℕ) :
    ∃ y z : ℕ, x < y ∧ y ^ 2 = 2 * z ^ 2 + 1 := by
  induction x with
  | zero => exact ⟨1, 0, by decide, by decide⟩
  | succ x ih =>
      obtain ⟨y, z, hy, heq⟩ := ih
      refine ⟨3 * y + 4 * z, 2 * y + 3 * z, by omega, ?_⟩
      calc
        (3 * y + 4 * z) ^ 2 = 9 * y ^ 2 + 24 * y * z + 16 * z ^ 2 := by ring
        _ = 2 * (2 * y + 3 * z) ^ 2 + 1 := by
          linear_combination heq

private theorem polynomialPellConstant {D : Type*} [CommRing D] [LinearOrder D]
    [IsStrictOrderedRing D] {y z : D[X]} (h : y ^ 2 = 2 * z ^ 2 + 1) :
    y.natDegree = 0 := by
  let K := AlgebraicClosure (FractionRing D)
  let f : D →+* K := (algebraMap (FractionRing D) K).comp (algebraMap D (FractionRing D))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing D) K).injective.comp (IsFractionRing.injective D (FractionRing D))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (n := 2) (by decide)
  let Y := y.map f
  let Z := z.map f
  have hY : Y ^ 2 = 2 * Z ^ 2 + 1 := by
    simpa [Y, Z] using congrArg (Polynomial.map f) h
  have hsC : (C s : K[X]) ^ 2 = 2 := by
    rw [← C_pow, hs]
    simpa only [one_add_one_eq_two, map_one] using (map_add (C : K →+* K[X]) 1 1)
  let a := Y + C s * Z
  let b := Y - C s * Z
  have hab : a * b = 1 := by
    dsimp [a, b]
    calc
      (Y + C s * Z) * (Y - C s * Z) = Y ^ 2 - C s ^ 2 * Z ^ 2 := by ring
      _ = 1 := by rw [hY, hsC]; ring
  have ha : a ≠ 0 := by
    intro hzero
    simp [hzero] at hab
  have hb : b ≠ 0 := by
    intro hzero
    simp [hzero] at hab
  have hsum : a.natDegree + b.natDegree = 0 := by
    rw [← natDegree_mul ha hb, hab, natDegree_one]
  have hd : (a + b).natDegree ≤ 0 := by
    exact (natDegree_add_le a b).trans (by omega)
  have hadd : a + b = 2 * Y := by
    dsimp [a, b]
    ring
  rw [hadd] at hd
  by_cases hy : Y = 0
  · simpa [Y, natDegree_map_eq_of_injective hf] using congrArg Polynomial.natDegree hy
  · have htwo : (2 : K[X]) ≠ 0 := by norm_num
    rw [natDegree_mul htwo hy] at hd
    have hYzero : Y.natDegree = 0 := by omega
    simpa [Y, natDegree_map_eq_of_injective hf] using hYzero

private theorem notBelowOfNatDegreeLt {D : Type*} [CommRing D] [LinearOrder D]
    [IsStrictOrderedRing D] {p q : D[X]} (hp : 0 ≤ p.leadingCoeff)
    (hdegree : q.natDegree < p.natDegree) : ¬ Below p q := by
  change ¬ 0 < (q - p).leadingCoeff
  change ¬ 0 < (q - p).coeff (q - p).natDegree
  rw [natDegree_sub_eq_right_of_natDegree_lt hdegree, coeff_sub,
    coeff_eq_zero_of_natDegree_lt hdegree, zero_sub]
  exact not_lt.mpr (neg_nonpos.mpr hp)

theorem OMA.solution : type_of% @OMA.S_mo_405692.main := by
  refine ⟨naturalPellAbove, ?_⟩
  intro D _ _ _ R _ _ hex
  obtain ⟨u, _, _, h⟩ := hex
  let x : D[X] := X ^ (u.natDegree + 1)
  have hx : Admissible R x := by
    constructor
    · intro i
      change (X ^ (u.natDegree + 1)).coeff i ∈ R i
      rw [coeff_X_pow]
      split
      · exact (R i).one_mem
      · exact (R i).zero_mem
    · change 0 ≤ (X ^ (u.natDegree + 1) : D[X]).leadingCoeff
      rw [leadingCoeff_X_pow]
      exact zero_le_one
  obtain ⟨w, y, z, hw, _, _, hlower, _, hwlt, hPell⟩ := h x hx
  have hy : y.natDegree = 0 := polynomialPellConstant hPell
  have hwdeg : w.natDegree = 0 := by
    by_contra hne
    exact notBelowOfNatDegreeLt hw.2 (by omega) hwlt
  have hwp : (w + 1).natDegree ≤ 0 := by
    simpa [hwdeg] using natDegree_add_le w 1
  have hprod : (u * (w + 1)).natDegree ≤ u.natDegree := by
    exact natDegree_mul_le.trans (by omega)
  exact notBelowOfNatDegreeLt hx.2 (by simpa [x] using Nat.lt_succ_of_le hprod) hlower
