import OMAStatements.S_mo_458100

open OMA.S_mo_458100 ComplexConjugate
open scoped Pointwise

namespace OMA.X_mo_458100

private def valuationCondition (n d p : ℕ) : Prop := padicValNat p n + 1 ∣ 2 * padicValNat p d

private lemma chi_real (n d e : ℕ) :
    chi n d e = conj (chi n d e) ↔ ∃ z : ℤ, 2 * K n d e = (z : ℝ) := by
  let w : ℂ := 2 * Real.pi * Complex.I
  let t := K n d e
  have hw : w ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  change Complex.exp (w * (t : ℂ)) = conj (Complex.exp (w * (t : ℂ))) ↔ _
  have hc : conj (w * (t : ℂ)) = -(w * (t : ℂ)) := by simp [w, map_ofNat]
  rw [← Complex.exp_conj, hc, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨z,hz⟩
    have h : w * (2 * (t : ℂ)) = w * (z : ℂ) := by
      change w * (t : ℂ) = -(w * (t : ℂ)) + (z:ℂ)*w at hz
      linear_combination hz
    exact ⟨z, by exact_mod_cast mul_left_cancel₀ hw h⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    change w * (t : ℂ) = -(w * (t : ℂ)) + (z:ℂ)*w
    have h : 2 * (t : ℂ) = (z : ℂ) := by exact_mod_cast hz
    linear_combination w * h

private lemma mem_criterion {n d : ℕ} (hn : n ≠ 0) :
    d ∈ C n ↔ d ∣ n ∧ ∀ p ∈ n.primeFactors, valuationCondition n d p := by
  change (d ∣ n ∧ ∀ e, e ∣ n → chi n d e = conj (chi n d e)) ↔ _
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd, fun p hp => ?_⟩
    obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    letI : Fact p.Prime := ⟨hp⟩
    unfold valuationCondition
    by_cases hpd : p ∣ d
    · obtain ⟨z,hz⟩ := (chi_real n d p).mp (h p hpn)
      have hpf : p.primeFactors = {p} := by
        simpa using Nat.primeFactors_prime_pow (k := 1) one_ne_zero hp
      simp only [K, Nat.gcd_eq_right hpd, hpf, Finset.sum_singleton, padicValNat_self,
        Nat.cast_one, mul_one] at hz
      have hden : (padicValNat p n : ℝ) + 1 ≠ 0 := by positivity
      have he : (2 : ℝ) * (padicValNat p d : ℝ) =
          ((padicValNat p n : ℝ) + 1) * (z : ℝ) := by
        rw [← mul_div_assoc, div_eq_iff hden] at hz
        simpa [mul_comm] using hz
      apply Int.natCast_dvd_natCast.mp
      refine ⟨z, ?_⟩
      apply Int.cast_injective (α := ℝ)
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using he
    · simp [padicValNat.eq_zero_of_not_dvd hpd]
  · rintro ⟨hd,h⟩
    refine ⟨hd,fun e he => (chi_real n d e).mpr ?_⟩
    classical
    have hex (p) (hp : p ∈ (Nat.gcd d e).primeFactors) :
        ∃ z : ℕ, 2 * ((padicValNat p d * padicValNat p e : ℝ) /
          (padicValNat p n + 1)) = (z : ℝ) := by
      obtain ⟨hp,hpd,hnz⟩ := Nat.mem_primeFactors.mp hp
      have hpn := (hpd.trans (Nat.gcd_dvd_left _ _)).trans hd
      obtain ⟨z,hz⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩)
      refine ⟨z * padicValNat p e, ?_⟩
      have hcast : 2 * (padicValNat p d : ℝ) =
          ((padicValNat p n : ℝ)+1) * (z : ℝ) := by exact_mod_cast hz
      have hden : ((padicValNat p n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hden]
      linear_combination (padicValNat p e : ℝ) * hcast
    choose! z hz using hex
    refine ⟨∑ p ∈ (Nat.gcd d e).primeFactors, (z p : ℤ), ?_⟩
    rw [Int.cast_sum, K, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by simpa using hz p hp

private lemma split_condition {u v x y p : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : u.Coprime v)
    (hx : x ∣ u) (hy : y ∣ v) (hp : p ∈ u.primeFactors) :
    valuationCondition (u*v) (x*y) p ↔ valuationCondition u x p := by
  obtain ⟨hpp,hpu,_⟩ := Nat.mem_primeFactors.mp hp
  letI : Fact p.Prime := ⟨hpp⟩
  have hpv : ¬ p ∣ v := fun hpv => hpp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpu hpv)
  have hpy : ¬ p ∣ y := fun h => hpv (h.trans hy)
  unfold valuationCondition
  rw [padicValNat.mul hu hv, padicValNat.mul (ne_zero_of_dvd_ne_zero hu hx) (ne_zero_of_dvd_ne_zero hv hy),
    padicValNat.eq_zero_of_not_dvd hpv, padicValNat.eq_zero_of_not_dvd hpy, add_zero, add_zero]

private lemma mem_multiply {u v x y : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : u.Coprime v)
    (hx : x ∣ u) (hy : y ∣ v) :
    x*y ∈ C (u*v) ↔ x ∈ C u ∧ y ∈ C v := by
  simp only [mem_criterion hu, mem_criterion hv, mem_criterion (mul_ne_zero hu hv),
    hx, hy, mul_dvd_mul hx hy, true_and]
  rw [Nat.primeFactors_mul hu hv]
  constructor
  · intro h
    refine ⟨fun p hp => (split_condition hu hv hc hx hy hp).mp (h p (Finset.mem_union_left _ hp)),
      fun p hp => ?_⟩
    apply (split_condition hv hu hc.symm hy hx hp).mp
    simpa only [mul_comm v u, mul_comm y x] using h p (Finset.mem_union_right _ hp)
  · rintro ⟨h₁,h₂⟩ p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (split_condition hu hv hc hx hy hp).mpr (h₁ p hp)
    · simpa only [mul_comm v u, mul_comm y x] using
        (split_condition hv hu hc.symm hy hx hp).mpr (h₂ p hp)

end OMA.X_mo_458100

open OMA.X_mo_458100

theorem OMA.solution : type_of% @OMA.S_mo_458100.main := by
  classical
  constructor
  · intro n hn d hd
    obtain ⟨hd,hcop⟩ := hd
    let e := n/d
    have he : d*e = n := Nat.mul_div_cancel' hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
    have he0 : e ≠ 0 := by intro h; simp [h] at he; omega
    ext x
    change x ∈ C d * C e ↔ x ∈ C n
    rw [← he, Set.mem_mul]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact (mem_multiply hd0 he0 hcop ((mem_criterion hd0).mp ha).1 ((mem_criterion he0).mp hb).1).mpr ⟨ha,hb⟩
    · intro hx
      have hmain := ((mem_criterion (mul_ne_zero hd0 he0)).mp hx).1
      have hde : x.gcd d * x.gcd e = x :=
        (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hmain
      have ha := x.gcd_dvd_right d
      have hb := x.gcd_dvd_right e
      have hmem := (mem_multiply hd0 he0 hcop ha hb).mp (by rwa [hde])
      exact ⟨_,hmem.1,_,hmem.2,hde⟩
  · intro p a hp
    letI : Fact p.Prime := ⟨hp⟩
    have hpa : p^a ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hcrit (k : ℕ) (hk : k ≤ a) :
        p^k ∈ C (p^a) ↔ a+1 ∣ 2*k := by
      rw [mem_criterion hpa, and_iff_right (pow_dvd_pow _ hk)]
      cases a with
      | zero => simp
      | succ a =>
        rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
        simp [valuationCondition, padicValNat.prime_pow]
    have hclass (k : ℕ) (hk : k ≤ a) (h : a+1 ∣ 2*k) :
        k = 0 ∨ (¬ Even a ∧ k = (a+1)/2) := by
      obtain ⟨b,hb⟩ := h
      by_cases hb0 : b = 0
      · left; simp [hb0] at hb; omega
      · have hb1 : b = 1 := by
          by_contra h
          have hm := Nat.mul_le_mul_left (a+1) (show 2 ≤ b by omega)
          omega
        rw [hb1,mul_one] at hb
        right
        refine ⟨?_,by omega⟩
        rintro ⟨j,hj⟩
        omega
    have hone : (1 : ℕ) ∈ C (p^a) := by
      simpa using (hcrit 0 (Nat.zero_le a)).mpr (dvd_zero _)
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp ((mem_criterion hpa).mp hx).1
      rcases hclass k hk ((hcrit k hk).mp hx) with rfl | ⟨hna,rfl⟩
      · by_cases ha : Even a <;> simp [ha]
      · simp [hna]
    · by_cases ha : Even a
      · simp [ha]; rintro rfl; exact hone
      · simp [ha]
        rintro (rfl | rfl)
        · exact hone
        · have hoa : Odd a := Nat.not_even_iff_odd.mp ha
          obtain ⟨b,hb⟩ := hoa
          apply (hcrit ((a+1)/2) (by omega)).mpr
          exact ⟨1,by omega⟩
