import OMAStatements.S_mo_378402
import Mathlib

open ArithmeticFunction Finset

theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hqmod hk hcop ho hperf hdiv
  let A := sigma 1 (q^k)
  let B := sigma 1 (n^2)
  have he : A*B = 2*(q^k*n^2) := by
    simpa [A,B,isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left k).pow_right 2),
      Nat.mul_assoc] using hperf
  have hA : A = ∑ j ∈ range (k+1), q^j := sigma_one_apply_prime_pow hq
  have hq2 : (q : ZMod 2) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff q 1 2).mpr
    change q%2=1%2
    omega
  have hA2 : 2 ∣ A := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [hA]
    push_cast
    simp [hq2]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (k+1) 2).mpr (by omega)
  have hAcop : q.Coprime A := by
    rw [hq.coprime_iff_not_dvd]
    intro hh
    have hcast := (ZMod.natCast_eq_zero_iff A q).mpr hh
    haveI : NeZero q := ⟨hq.ne_zero⟩
    rw [hA, sum_range_succ'] at hcast
    push_cast at hcast
    simp [pow_succ] at hcast
    haveI : Fact q.Prime := ⟨hq⟩
    exact one_ne_zero hcast
  obtain ⟨c,hc⟩ := hA2
  have hmul : c*B = q^k*n^2 := by rw [hc] at he; nlinarith only [he]
  have ho' : Odd (c*B) := hmul ▸ ho
  have hBodd := (Nat.odd_mul.mp ho').2
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  obtain ⟨d,hd⟩ := hdiv
  change B=n*d at hd
  have hcd : c*d=q^k*n := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    (by rw [hd] at hmul; nlinarith only [hmul])
  have hcop' : c.Coprime (q^k) := (hAcop.coprime_dvd_right (show c ∣ A by rw [hc]; exact dvd_mul_left _ _)).symm.pow_right _
  have hcn : c ∣ n := hcop'.dvd_of_dvd_mul_left ⟨d,hcd.symm⟩
  obtain ⟨e,hcB⟩ := hcn.trans (show n ∣ B from ⟨d,hd⟩)
  have heodd := (Nat.odd_mul.mp (hcB ▸ hBodd)).2
  change Nat.gcd A B = A/2
  rw [hc,hcB, Nat.mul_comm 2 c, Nat.gcd_mul_left, Nat.coprime_two_left.mpr heodd]
  omega
