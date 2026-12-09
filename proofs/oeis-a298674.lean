import OMAStatements.S_oeis_a298674

open Finset

namespace OMA.S_oeis_a298674

private theorem sum_residues {k : ℕ} [NeZero k] (f : ZMod k → ℤ) :
    (∑ n ∈ Icc 1 k, f (n : ZMod k)) = ∑ z : ZMod k, f z := by
  have hfin (i : Fin k) : ZMod.finEquiv k i = ((i : ℕ) : ZMod k) := by
    have hv : (ZMod.finEquiv k i).val = i.val := by
      cases k with
      | zero => exact Fin.elim0 i
      | succ k => rfl
    rw [← hv, ZMod.natCast_zmod_val]
  calc
    _ = ∑ n ∈ range k, f ((1 : ZMod k) + n) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp
    _ = ∑ i : Fin k, f ((1 : ZMod k) + (i : ℕ)) :=
      (Fin.sum_univ_eq_sum_range (fun n => f ((1 : ZMod k) + n)) k).symm
    _ = ∑ z : ZMod k, f (1 + z) :=
      Fintype.sum_bijective _ (ZMod.finEquiv k).bijective _ _ (fun i => by rw [hfin])
    _ = _ := Fintype.sum_bijective _ (AddGroup.addLeft_bijective (1 : ZMod k)) _ _ (fun _ => rfl)

private def pairCount (k a b h : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 k, if a ∣ n ∧ b ∣ n + h then 1 else 0

-- Matching congruence classes are translated by a Bézout multiple.
private theorem pairCount_pow {k a b h e : ℕ} (hk : k ≠ 0) (ha : a ∣ k)
    (hb : b ∣ k) (hsq : Squarefree a) (he : e ≠ 0) :
    pairCount k a b (h ^ e) = pairCount k a b h := by
  classical
  let _ : NeZero k := ⟨hk⟩
  let g := a.gcd b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hiff : g ∣ h ^ e ↔ g ∣ h := (hsq.squarefree_of_dvd hga).dvd_pow_iff_dvd he
  by_cases hh : g ∣ h
  · have hdelta : (g : ℤ) ∣ (h : ℤ) - ((h ^ e : ℕ) : ℤ) :=
      dvd_sub (Int.natCast_dvd_natCast.mpr hh) (Int.natCast_dvd_natCast.mpr (hiff.mpr hh))
    obtain ⟨t, ht⟩ := hdelta
    let s : ℤ := a * Nat.gcdA a b * t
    have hsa : (a : ℤ) ∣ s := ⟨Nat.gcdA a b * t, by simp [s, mul_assoc]⟩
    have hsb : (b : ℤ) ∣ s + ((h ^ e : ℕ) : ℤ) - h := by
      refine ⟨-Nat.gcdB a b * t, ?_⟩
      calc
        _ = s - (g : ℤ) * t := by linarith [ht]
        _ = _ := by rw [show (g : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b from
          Nat.gcd_eq_gcd_ab a b]; simp only [s]; ring
    let A := ZMod.castHom ha (ZMod a)
    let B := ZMod.castHom hb (ZMod b)
    let f (j : ℕ) (z : ZMod k) : ℤ :=
      if A z = 0 ∧ B (z + j) = 0 then 1 else 0
    have hpair (j : ℕ) : pairCount k a b j = ∑ z : ZMod k, f j z := by
      rw [← sum_residues (f j)]
      apply sum_congr rfl
      intro n hn
      have hA : A (n : ZMod k) = 0 ↔ a ∣ n := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
      have hB : B ((n : ZMod k) + j) = 0 ↔ b ∣ n + j := by
        rw [← Nat.cast_add, map_natCast, ZMod.natCast_eq_zero_iff]
      simp only [f, hA, hB]
    have hAs : A (s : ZMod k) = 0 := by
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hsa
    have hBs : B (s : ZMod k) + B ((h ^ e : ℕ) : ZMod k) = B (h : ZMod k) := by
      apply sub_eq_zero.mp
      rw [← map_add, ← map_sub, ← Int.cast_natCast h, ← Int.cast_natCast (h ^ e),
        ← Int.cast_add, ← Int.cast_sub, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hsb
    rw [hpair, hpair]
    symm
    apply Fintype.sum_bijective (fun z : ZMod k => z + (s : ZMod k))
      (AddGroup.addRight_bijective (s : ZMod k))
    intro z
    simp only [f, map_add, hAs, add_zero, add_assoc, hBs]
  · have hzero (j : ℕ) (hj : ¬ g ∣ j) : pairCount k a b j = 0 := by
      apply sum_eq_zero
      intro n hn
      apply if_neg
      intro ⟨han, hbnj⟩
      apply hj
      exact (Nat.dvd_add_iff_right (hga.trans han)).mpr (hgb.trans hbnj)
    rw [hzero h hh, hzero _ (fun hp => hh (hiff.mp hp))]

private def weight (d : ℕ) : ℤ := (d : ℤ) * ArithmeticFunction.moebius d

private theorem rowSum_expand (h k : ℕ) :
    shiftedRowSum h k =
      ∑ d ∈ k.divisors, ∑ a ∈ d.divisors, ∑ b ∈ (k / d).divisors,
        (weight a * weight b) * pairCount k a b h := by
  classical
  simp only [shiftedRowSum, coefficient, sum_filter, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  simp_rw [sum_comm (s := Icc 1 k) (t := d.divisors)]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [pairCount, mul_sum]
  apply sum_congr rfl
  intro n hn
  by_cases h₁ : a ∣ n <;> by_cases h₂ : b ∣ n + h <;> simp [h₁, h₂, weight]

end OMA.S_oeis_a298674

open OMA.S_oeis_a298674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298674.main := by
  intro h k e _ hk he
  rw [rowSum_expand, rowSum_expand]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases hsq : Squarefree a
  · have hdk := (Nat.mem_divisors.mp hd).1
    have hak := (Nat.mem_divisors.mp ha).1.trans hdk
    have hbk := (Nat.mem_divisors.mp hb).1.trans (Nat.div_dvd_of_dvd hdk)
    rw [pairCount_pow hk.ne' hak hbk hsq he.ne']
  · simp [weight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
