import OMAStatements.S_mo_391224
import Mathlib

-- Problem: Singling out irreducible components
-- Statement: statements/mo-391224.lean (declaration OMA.S_mo_391224.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_391224

open MvPolynomial

variable {K : Type*} [Field K] {m n : ℕ}

private noncomputable abbrev coord (K : Type*) [Field K] {n : ℕ} (hn : 4 ≤ n)
    (i : Fin 4) : Ambient K n := X (Fin.castLE hn i)

private noncomputable abbrev eqIdeal (K : Type*) [Field K] (m : ℕ) {n : ℕ} (hn : 4 ≤ n) :=
  Ideal.span (equations K m hn)

private noncomputable abbrev graphIdeal (K : Type*) [Field K] (m n : ℕ) :=
  RingHom.ker (graphMap K m n)

private noncomputable abbrev axisIdeal (K : Type*) [Field K] (n : ℕ) :=
  RingHom.ker (axisMap K n)

private theorem graph_X (i : Fin n) :
    graphMap K m n (X i) = if i.val = 0 then Polynomial.X
      else if i.val = 1 then Polynomial.X ^ a m
      else if i.val = 2 then Polynomial.X ^ b m
      else if i.val = 3 then Polynomial.X ^ c m
      else 0 := eval₂Hom_X' _ _ _

private theorem axis_X (i : Fin n) :
    axisMap K n (X i) = if i.val = 0 then Polynomial.X else 0 :=
  eval₂Hom_X' _ _ _

@[local simp] private theorem graph_C (k : K) :
    graphMap K m n (C k) = Polynomial.C k := eval₂Hom_C _ _ _

@[local simp] private theorem axis_C (k : K) :
    axisMap K n (C k) = Polynomial.C k := eval₂Hom_C _ _ _

@[local simp] private theorem graph_coord_zero (hn : 4 ≤ n) :
    graphMap K m n (coord K hn 0) = Polynomial.X := by simp [coord, graph_X]

@[local simp] private theorem graph_coord_one (hn : 4 ≤ n) :
    graphMap K m n (coord K hn 1) = Polynomial.X ^ a m := by simp [coord, graph_X]

@[local simp] private theorem graph_coord_two (hn : 4 ≤ n) :
    graphMap K m n (coord K hn 2) = Polynomial.X ^ b m := by simp [coord, graph_X]

@[local simp] private theorem graph_coord_three (hn : 4 ≤ n) :
    graphMap K m n (coord K hn 3) = Polynomial.X ^ c m := by simp [coord, graph_X]

@[local simp] private theorem axis_coord_zero (hn : 4 ≤ n) :
    axisMap K n (coord K hn 0) = Polynomial.X := by simp [coord, axis_X]

@[local simp] private theorem axis_coord_one (hn : 4 ≤ n) :
    axisMap K n (coord K hn 1) = 0 := by simp [coord, axis_X]

@[local simp] private theorem axis_coord_two (hn : 4 ≤ n) :
    axisMap K n (coord K hn 2) = 0 := by simp [coord, axis_X]

@[local simp] private theorem axis_coord_three (hn : 4 ≤ n) :
    axisMap K n (coord K hn 3) = 0 := by simp [coord, axis_X]

private theorem graph_extra (i : Fin n) (hi : 4 ≤ i.val) :
    graphMap K m n (X i) = 0 := by
  rw [graph_X]
  split_ifs <;> first | rfl | omega

private theorem axis_extra (i : Fin n) (hi : i.val ≠ 0) :
    axisMap K n (X i) = 0 := by simp [axis_X, hi]

private theorem degree_equations (hn : 4 ≤ n) (f : Ambient K n)
    (hf : f ∈ equations K m hn) : f.totalDegree ≤ m + 2 := by
  change f ∈ ({coord K hn 1 ^ (m + 2) - coord K hn 2 ^ (m + 1),
    coord K hn 2 ^ (m + 2) - coord K hn 3 ^ (m + 1),
    coord K hn 1 * coord K hn 3 - coord K hn 0 ^ m * coord K hn 2 ^ 2} : Set _) ∪
    (X '' {i : Fin n | 4 ≤ i.val}) at hf
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with (rfl | rfl | rfl) | ⟨i, _, rfl⟩
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_pow _ _).trans (by simp [coord, totalDegree_X])
    · exact (totalDegree_pow _ _).trans (by simp [coord, totalDegree_X])
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_pow _ _).trans (by simp [coord, totalDegree_X])
    · exact (totalDegree_pow _ _).trans (by simp [coord, totalDegree_X])
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simp [coord, totalDegree_X])
    · apply (totalDegree_mul _ _).trans
      have hx := totalDegree_pow (coord K hn 0) m
      have hz := totalDegree_pow (coord K hn 2) 2
      simp only [coord, totalDegree_X, mul_one] at hx hz ⊢
      omega
  · rw [totalDegree_X]
    omega

private theorem exponent_yz (m : ℕ) : a m * (m + 2) = b m * (m + 1) := by
  unfold a b
  ring

private theorem exponent_zw (m : ℕ) : b m * (m + 2) = c m * (m + 1) := by
  unfold b c
  ring

private theorem exponent_yw (m : ℕ) : a m + c m = m + b m * 2 := by
  unfold a b c
  ring

private theorem eqIdeal_le_graph (hn : 4 ≤ n) :
    eqIdeal K m hn ≤ graphIdeal K m n := by
  apply Ideal.span_le.mpr
  intro f hf
  change graphMap K m n f = 0
  change f ∈ ({coord K hn 1 ^ (m + 2) - coord K hn 2 ^ (m + 1),
    coord K hn 2 ^ (m + 2) - coord K hn 3 ^ (m + 1),
    coord K hn 1 * coord K hn 3 - coord K hn 0 ^ m * coord K hn 2 ^ 2} : Set _) ∪
    (X '' {i : Fin n | 4 ≤ i.val}) at hf
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  · simp only [map_sub, map_pow, graph_coord_one, graph_coord_two, ← pow_mul, exponent_yz,
      sub_self]
  · simp only [map_sub, map_pow, graph_coord_two, graph_coord_three, ← pow_mul, exponent_zw,
      sub_self]
  · simp only [map_sub, map_mul, map_pow, graph_coord_zero, graph_coord_one,
      graph_coord_two, graph_coord_three, ← pow_mul, ← pow_add, exponent_yw, sub_self]
  · exact graph_extra i hi

private theorem eqIdeal_le_axis (hn : 4 ≤ n) :
    eqIdeal K m hn ≤ axisIdeal K n := by
  apply Ideal.span_le.mpr
  intro f hf
  change axisMap K n f = 0
  change f ∈ ({coord K hn 1 ^ (m + 2) - coord K hn 2 ^ (m + 1),
    coord K hn 2 ^ (m + 2) - coord K hn 3 ^ (m + 1),
    coord K hn 1 * coord K hn 3 - coord K hn 0 ^ m * coord K hn 2 ^ 2} : Set _) ∪
    (X '' {i : Fin n | 4 ≤ i.val}) at hf
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  · simp [map_pow, zero_pow (show m + 2 ≠ 0 by omega)]
  · simp [map_pow, zero_pow (show m + 2 ≠ 0 by omega)]
  · simp
  · exact axis_extra i (by
      change 4 ≤ i.val at hi
      omega)

private theorem polynomial_surjective (F : Ambient K n →+* Polynomial K) (x : Ambient K n)
    (hC : ∀ k, F (C k) = Polynomial.C k) (hx : F x = Polynomial.X) :
    Function.Surjective F := by
  let G : Polynomial K →+* Ambient K n := Polynomial.eval₂RingHom C x
  have hFG : F.comp G = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro k
      simp [G, hC]
    · simp [G, hx]
  intro p
  exact ⟨G p, DFunLike.congr_fun hFG p⟩

private theorem dimension_of_surjective (F : Ambient K n →+* Polynomial K)
    (hF : Function.Surjective F) : ringKrullDim (Ambient K n ⧸ RingHom.ker F) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hF),
    Polynomial.ringKrullDim_of_isNoetherianRing]
  simp

private theorem graph_dimension (hn : 4 ≤ n) :
    ringKrullDim (Ambient K n ⧸ graphIdeal K m n) = 1 :=
  dimension_of_surjective _ (polynomial_surjective _ (coord K hn 0) graph_C (graph_coord_zero hn))

private theorem axis_dimension (hn : 4 ≤ n) :
    ringKrullDim (Ambient K n ⧸ axisIdeal K n) = 1 :=
  dimension_of_surjective _ (polynomial_surjective _ (coord K hn 0) axis_C (axis_coord_zero hn))

private theorem axis_not_le_graph (hn : 4 ≤ n) :
    ¬ axisIdeal K n ≤ graphIdeal K m n := by
  intro h
  have hY : coord K hn 1 ∈ axisIdeal K n := axis_coord_one hn
  have hG : graphMap K m n (coord K hn 1) = 0 := h hY
  exact (pow_ne_zero _ Polynomial.X_ne_zero) ((graph_coord_one hn).symm.trans hG)

private theorem graph_not_le_axis (hn : 4 ≤ n) :
    ¬ graphIdeal K m n ≤ axisIdeal K n := by
  intro h
  let f : Ambient K n := coord K hn 1 - coord K hn 0 ^ a m
  have hf : f ∈ graphIdeal K m n := by
    change graphMap K m n f = 0
    simp [f]
  have hA : axisMap K n f = 0 := h hf
  simp [f] at hA

-- The three relations have precisely the axis and graph solutions over a field.
private theorem field_solutions {F : Type*} [Field F] (m : ℕ) (x y z w : F)
    (hyz : y ^ (m + 2) = z ^ (m + 1)) (hzw : z ^ (m + 2) = w ^ (m + 1))
    (hyw : y * w = x ^ m * z ^ 2) :
    (y = 0 ∧ z = 0 ∧ w = 0) ∨
      (y = x ^ a m ∧ z = x ^ b m ∧ w = x ^ c m) := by
  by_cases hy : y = 0
  · left
    have hzpow : z ^ (m + 1) = 0 := by
      rw [← hyz, hy, zero_pow (by omega)]
    have hz : z = 0 := by
      by_contra hnz
      exact (pow_ne_zero _ hnz) hzpow
    have hwpow : w ^ (m + 1) = 0 := by
      rw [← hzw, hz, zero_pow (by omega)]
    have hw : w = 0 := by
      by_contra hnz
      exact (pow_ne_zero _ hnz) hwpow
    exact ⟨hy, hz, hw⟩
  right
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hyz
    exact pow_ne_zero _ hy hyz
  let r := z / y
  let s := w / z
  have hyr : y = r ^ (m + 1) := by
    dsimp [r]
    rw [div_pow, eq_div_iff (pow_ne_zero _ hy), ← pow_succ']
    exact hyz
  have hzs : z = s ^ (m + 1) := by
    dsimp [s]
    rw [div_pow, eq_div_iff (pow_ne_zero _ hz), ← pow_succ']
    exact hzw
  have hsr : s = x ^ m * r := by
    dsimp [s, r]
    rw [← mul_div_assoc, div_eq_div_iff hz hy]
    simpa only [pow_two, mul_assoc, mul_comm w y] using hyw
  have hzr : z = r * y := by simp [r, hy]
  have hws : w = s * z := by simp [s, hz]
  have hr : r = x ^ (m * (m + 1)) := by
    apply mul_right_cancel₀ (pow_ne_zero (m + 1) (div_ne_zero hz hy))
    calc
      r * r ^ (m + 1) = z := by rw [← hyr, ← hzr]
      _ = x ^ (m * (m + 1)) * r ^ (m + 1) := by rw [hzs, hsr, mul_pow, pow_mul]
  have hy' : y = x ^ a m := by
    rw [hyr, hr, ← pow_mul]
    congr 1
    unfold a
    ring
  have hz' : z = x ^ b m := by
    rw [hzr, hr, hy', ← pow_add]
    congr 1
    unfold a b
    ring
  have hw' : w = x ^ c m := by
    rw [hws, hsr, hr, hz', ← pow_add, ← pow_add]
    congr 1
    unfold b c
    ring
  exact ⟨hy', hz', hw'⟩

-- A prime above the equations contains the kernel of one of the two substitutions.
private theorem prime_above_equations (hn : 4 ≤ n) (J : Ideal (Ambient K n))
    (hJ : J.IsPrime) (hIJ : eqIdeal K m hn ≤ J) :
    graphIdeal K m n ≤ J ∨ axisIdeal K n ≤ J := by
  let _ : J.IsPrime := hJ
  let F := FractionRing (Ambient K n ⧸ J)
  let q : Ambient K n →+* F := (algebraMap (Ambient K n ⧸ J) F).comp (Ideal.Quotient.mk J)
  have hq (f : Ambient K n) : q f = 0 ↔ f ∈ J := by
    change algebraMap (Ambient K n ⧸ J) F (Ideal.Quotient.mk J f) = 0 ↔ f ∈ J
    rw [← map_zero (algebraMap (Ambient K n ⧸ J) F),
      (IsFractionRing.injective (Ambient K n ⧸ J) F).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let x := q (coord K hn 0)
  let y := q (coord K hn 1)
  let z := q (coord K hn 2)
  let w := q (coord K hn 3)
  have hrel (f : Ambient K n) (hf : f ∈ equations K m hn) : q f = 0 :=
    (hq f).2 (hIJ (Ideal.subset_span hf))
  have hyz : y ^ (m + 2) = z ^ (m + 1) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_pow] using hrel _ (Or.inl (Or.inl rfl))
  have hzw : z ^ (m + 2) = w ^ (m + 1) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_pow] using hrel _ (Or.inl (Or.inr (Or.inl rfl)))
  have hyw : y * w = x ^ m * z ^ 2 := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_pow] using hrel _ (Or.inl (Or.inr (Or.inr rfl)))
  have hextra (i : Fin n) (hi : 4 ≤ i.val) : q (X i) = 0 :=
    hrel _ (Or.inr ⟨i, hi, rfl⟩)
  let E : Polynomial K →+* F := Polynomial.eval₂RingHom (q.comp C) x
  rcases field_solutions m x y z w hyz hzw hyw with ⟨hy, hz, hw⟩ | ⟨hy, hz, hw⟩
  · right
    have h : q = E.comp (axisMap K n) := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [E]
      · intro i
        change q (X i) = E (axisMap K n (X i))
        by_cases hi : i.val < 4
        · have hcast : ∃ j : Fin 4, Fin.castLE hn j = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          obtain ⟨j, rfl⟩ := hcast
          change q (coord K hn j) = E (axisMap K n (coord K hn j))
          fin_cases j
          · simp [E, x]
          · simpa [E] using hy
          · simpa [E] using hz
          · simpa [E] using hw
        · rw [axis_extra i (by omega), map_zero, hextra i (by omega)]
    intro f hf
    change axisMap K n f = 0 at hf
    exact (hq f).1 (by rw [h, RingHom.comp_apply, hf, map_zero])
  · left
    have h : q = E.comp (graphMap K m n) := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [E]
      · intro i
        change q (X i) = E (graphMap K m n (X i))
        by_cases hi : i.val < 4
        · have hcast : ∃ j : Fin 4, Fin.castLE hn j = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          obtain ⟨j, rfl⟩ := hcast
          change q (coord K hn j) = E (graphMap K m n (coord K hn j))
          fin_cases j
          · simp [E, x]
          · simpa [E] using hy
          · simpa [E] using hz
          · simpa [E] using hw
        · rw [graph_extra i (by omega), map_zero, hextra i (by omega)]
    intro f hf
    change graphMap K m n f = 0 at hf
    exact (hq f).1 (by rw [h, RingHom.comp_apply, hf, map_zero])

-- Both components survive over every ideal between the defining ideal and their intersection.
private theorem minimalPrimes_between (hn : 4 ≤ n) (J : Ideal (Ambient K n))
    (hIJ : eqIdeal K m hn ≤ J) (hJP : J ≤ graphIdeal K m n) (hJL : J ≤ axisIdeal K n) :
    J.minimalPrimes = {graphIdeal K m n, axisIdeal K n} := by
  have hP : (graphIdeal K m n).IsPrime := RingHom.ker_isPrime (graphMap K m n)
  have hL : (axisIdeal K n).IsPrime := RingHom.ker_isPrime (axisMap K n)
  ext H
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change J.IsMinimalPrime H ↔ _
  constructor
  · intro hH
    rcases prime_above_equations hn H hH.isPrime (hIJ.trans hH.le) with hPH | hLH
    · exact Or.inl (le_antisymm (hH.2 ⟨hP, hJP⟩ hPH) hPH)
    · exact Or.inr (le_antisymm (hH.2 ⟨hL, hJL⟩ hLH) hLH)
  · rintro (rfl | rfl)
    · refine ⟨⟨hP, hJP⟩, ?_⟩
      intro H hH hHP
      rcases prime_above_equations hn H hH.1 (hIJ.trans hH.2) with hPH | hLH
      · exact hPH
      · exact (axis_not_le_graph hn (hLH.trans hHP)).elim
    · refine ⟨⟨hL, hJL⟩, ?_⟩
      intro H hH hHL
      rcases prime_above_equations hn H hH.1 (hIJ.trans hH.2) with hPH | hLH
      · exact (graph_not_le_axis hn (hPH.trans hHL)).elim
      · exact hLH

private theorem minimalPrimes_equations (hn : 4 ≤ n) :
    (eqIdeal K m hn).minimalPrimes = {graphIdeal K m n, axisIdeal K n} :=
  minimalPrimes_between hn _ le_rfl (eqIdeal_le_graph hn) (eqIdeal_le_axis hn)

open scoped BigOperators

private theorem mapped_monomial (F : Ambient K n →+* Polynomial K) (v : Fin n →₀ ℕ) (k : K) :
    F (monomial v k) = F (C k) * ∏ i ∈ v.support, F (X i) ^ v i := by
  simp only [monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow]

private theorem axis_monomial_zero {v : Fin n →₀ ℕ} (k : K) {i : Fin n}
    (hi : i ∈ v.support) (hi0 : i.val ≠ 0) : axisMap K n (monomial v k) = 0 := by
  rw [mapped_monomial, Finset.prod_eq_zero hi (by
    rw [axis_extra i hi0, zero_pow (Finsupp.mem_support_iff.mp hi)]), mul_zero]

private theorem graph_weight (i : Fin n) (hi : i.val ≠ 0) :
    graphMap K m n (X i) = 0 ∨
      ∃ e : ℕ, a m ≤ e ∧ graphMap K m n (X i) = Polynomial.X ^ e := by
  rw [graph_X, if_neg hi]
  split_ifs
  · exact Or.inr ⟨a m, le_rfl, rfl⟩
  · refine Or.inr ⟨b m, ?_, rfl⟩
    simp only [a, b, pow_two, Nat.mul_assoc]
    gcongr
    omega
  · refine Or.inr ⟨c m, ?_, rfl⟩
    simp only [a, c, pow_two]
    gcongr <;> omega
  · exact Or.inl rfl

private theorem X_pow_dvd_graph_monomial {v : Fin n →₀ ℕ} (k : K) {i : Fin n}
    (hi : i ∈ v.support) (hi0 : i.val ≠ 0) :
    Polynomial.X ^ a m ∣ graphMap K m n (monomial v k) := by
  classical
  rw [mapped_monomial]
  apply dvd_mul_of_dvd_right
  rw [← Finset.mul_prod_erase _ _ hi]
  apply dvd_mul_of_dvd_left
  rcases graph_weight (K := K) (m := m) i hi0 with hg | ⟨e, he, hg⟩
  · rw [hg, zero_pow (Finsupp.mem_support_iff.mp hi)]
    exact dvd_zero _
  · rw [hg, ← pow_mul]
    apply pow_dvd_pow
    exact he.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))

private theorem monomial_coeff_agree (v : Fin n →₀ ℕ) (k : K) {j : ℕ} (hj : j < a m) :
    (graphMap K m n (monomial v k)).coeff j = (axisMap K n (monomial v k)).coeff j := by
  by_cases h : ∃ i ∈ v.support, i.val ≠ 0
  · obtain ⟨i, hi, hi0⟩ := h
    rw [axis_monomial_zero k hi hi0, Polynomial.coeff_zero]
    exact (Polynomial.X_pow_dvd_iff.mp (X_pow_dvd_graph_monomial k hi hi0)) j hj
  · congr 1
    simp only [mapped_monomial, graph_C, axis_C]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi0 : i.val = 0 := by
      by_contra hne
      exact h ⟨i, hi, hne⟩
    rw [graph_X, axis_X, if_pos hi0, if_pos hi0]

private theorem axis_monomial_pure (hn : 4 ≤ n) (v : Fin n →₀ ℕ) (k : K)
    (h : ∀ i ∈ v.support, i.val = 0) :
    axisMap K n (monomial v k) = Polynomial.C k * Polynomial.X ^ v (Fin.castLE hn 0) := by
  classical
  rw [mapped_monomial, axis_C]
  congr 1
  calc
    _ = axisMap K n (coord K hn 0) ^ v (Fin.castLE hn 0) := by
      apply Finset.prod_eq_single (Fin.castLE hn (0 : Fin 4))
      · intro i hi hne
        exact (hne (Fin.ext (h i hi))).elim
      · intro hx
        simp only [Finsupp.mem_support_iff, not_not] at hx
        rw [hx, pow_zero]
    _ = _ := by rw [axis_coord_zero]

private theorem exponent_le_totalDegree (f : Ambient K n) {v : Fin n →₀ ℕ}
    (hv : v ∈ f.support) (i : Fin n) : v i ≤ f.totalDegree := by
  classical
  by_cases hi : i ∈ v.support
  · exact (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hi).trans (le_totalDegree hv)
  · simp only [Finsupp.mem_support_iff, not_not] at hi
    rw [hi]
    exact Nat.zero_le _

-- Before degree a, all non-axis monomials have zero coefficients on the graph.
private theorem graph_mem_axis_of_degree (hn : 4 ≤ n) (f : Ambient K n)
    (hf : f ∈ graphIdeal K m n) (hdeg : f.totalDegree < a m) :
    f ∈ axisIdeal K n := by
  classical
  change graphMap K m n f = 0 at hf
  change axisMap K n f = 0
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < a m
  · have heq : (graphMap K m n f).coeff j = (axisMap K n f).coeff j := by
      conv_lhs => rw [f.as_sum]
      conv_rhs => rw [f.as_sum]
      simp only [map_sum, Polynomial.finsetSum_coeff]
      exact Finset.sum_congr rfl (fun v _ => monomial_coeff_agree v (coeff v f) hj)
    rw [← heq, hf, Polynomial.coeff_zero]
  · conv_lhs => rw [f.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases h : ∃ i ∈ v.support, i.val ≠ 0
    · obtain ⟨i, hi, hi0⟩ := h
      rw [axis_monomial_zero _ hi hi0, Polynomial.coeff_zero]
    · have hall : ∀ i ∈ v.support, i.val = 0 := fun i hi =>
        not_not.mp (fun hne => h ⟨i, hi, hne⟩)
      have hlt := exponent_le_totalDegree f hv (Fin.castLE hn 0)
      rw [axis_monomial_pure hn v _ hall, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> first | rfl | omega

private theorem graph_is_top (hn : 4 ≤ n) : IsTopComponent (eqIdeal K m hn) (graphIdeal K m n) :=
  ⟨by rw [minimalPrimes_equations hn]; exact Set.mem_insert _ _,
    fun Q hQ => by
      rw [minimalPrimes_equations hn] at hQ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
      rcases hQ with rfl | rfl
      · exact le_rfl
      · rw [axis_dimension hn, graph_dimension hn]⟩

private theorem degree_lower_bound (hn : 4 ≤ n) (T : Set (Ambient K n))
    (hT : OnlyTopComponent (eqIdeal K m hn ⊔ Ideal.span T) (graphIdeal K m n)) :
    ∃ f ∈ T, a m ≤ f.totalDegree := by
  classical
  have hTP : Ideal.span T ≤ graphIdeal K m n := le_sup_right.trans hT.1.le
  by_contra h
  have hTL : Ideal.span T ≤ axisIdeal K n := by
    apply Ideal.span_le.mpr
    intro f hf
    exact graph_mem_axis_of_degree hn f (hTP (Ideal.subset_span hf))
      (lt_of_not_ge (fun hdeg => h ⟨f, hf, hdeg⟩))
  have hmins := minimalPrimes_between hn (eqIdeal K m hn ⊔ Ideal.span T) le_sup_left
    (sup_le (eqIdeal_le_graph hn) hTP) (sup_le (eqIdeal_le_axis hn) hTL)
  have hL : axisIdeal K n ∈ (eqIdeal K m hn ⊔ Ideal.span T).minimalPrimes := by
    rw [hmins]
    simp
  have hne : axisIdeal K n ≠ graphIdeal K m n := fun hEq => axis_not_le_graph hn hEq.le
  have hlt := hT.2 _ hL hne
  rw [axis_dimension hn, graph_dimension hn] at hlt
  exact (lt_irrefl 1) hlt

end OMA.S_mo_391224

open OMA.S_mo_391224

theorem OMA.solution : type_of% @OMA.S_mo_391224.main := by
  intro K _ _
  constructor
  · intro m _
    dsimp only
    have hn : 4 ≤ 4 := le_rfl
    have hne : graphIdeal K m 4 ≠ axisIdeal K 4 :=
      fun h => graph_not_le_axis hn h.le
    exact ⟨degree_equations hn, minimalPrimes_equations hn, hne, graph_dimension hn,
      axis_dimension hn, degree_lower_bound hn⟩
  · rintro ⟨B, n₀, D₀, hB⟩
    let n := max 4 n₀
    have hn : 4 ≤ n := le_max_left _ _
    have hn₀ : n₀ ≤ n := le_max_right _ _
    let m := 4 * B * n + D₀ + 1
    have hD₀ : D₀ ≤ m + 2 := by dsimp [m]; omega
    obtain ⟨T, hT, htop⟩ := hB n (m + 2) (equations K m hn) (graphIdeal K m n)
      hn₀ hD₀ (degree_equations hn) (graph_is_top hn)
    obtain ⟨f, hf, hdeg⟩ := degree_lower_bound hn T htop
    have hlt : B * n * (m + 2) ^ 2 < a m := by
      have hsize : m + 2 ≤ 2 * (m + 1) := by omega
      calc
        B * n * (m + 2) ^ 2 ≤ B * n * (2 * (m + 1)) ^ 2 := by gcongr
        _ = (4 * B * n) * (m + 1) ^ 2 := by ring
        _ < a m := by
          unfold a
          apply Nat.mul_lt_mul_of_pos_right
          · dsimp [m]
            omega
          · positivity
    exact (not_lt_of_ge (hdeg.trans (hT f hf))) hlt
