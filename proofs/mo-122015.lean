import OMAStatements.S_mo_122015

open OMA.S_mo_122015

namespace OMA.X_mo_122015

private theorem pair_eq_one {H : Type*} [Group H] (x y : H) {m n : ℕ}
    (hcop : m.Coprime n) (hx : x^m = 1) (hy : y^n = 1) (h : x*y = 1) :
    x = 1 ∧ y = 1 := by
  have hy' : y = x⁻¹ := eq_inv_of_mul_eq_one_right h
  have hxn : x^n = 1 := by
    rw [hy', inv_pow, inv_eq_one] at hy
    exact hy
  have hh : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop
    (orderOf_dvd_iff_pow_eq_one.mpr hx) (orderOf_dvd_iff_pow_eq_one.mpr hxn)
  have hx' := orderOf_eq_one_iff.mp hh
  exact ⟨hx', by rw [hy', hx', inv_one]⟩

end OMA.X_mo_122015

open OMA.X_mo_122015

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ M N _ hN x g hg hfix
  by_contra hne
  obtain ⟨t,i,k,hkpos,hk,hg'⟩ := M.stabilizer x g hfix hne
  let q := QuotientGroup.mk' N
  let a (i : Fin 3) := q (M.inertia i)
  have hpow (i : Fin 3) : a i ^ branchOrder i = 1 := by
    dsimp only [a]
    rw [← map_pow, ← M.inertia_order, pow_orderOf_eq_one, map_one]
  have hprod : a 0 * a 1 * a 2 = 1 := by simp only [a, ← map_mul, M.inertia_product, map_one]
  have hg0 : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
  have haK : a i ^ k = 1 := by
    rw [hg', map_mul, map_mul, map_inv, map_pow] at hg0
    have hh := congrArg (fun j => (q t)⁻¹ * j * q t) hg0
    simpa [a, mul_assoc] using hh
  have hp : (branchOrder i).Prime := by fin_cases i <;> decide
  have ha1 : a i = 1 := by
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr (hpow i)
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · exact orderOf_eq_one_iff.mp h
    · have hdk := orderOf_dvd_iff_pow_eq_one.mpr haK
      rw [h] at hdk
      exact (hk.not_ge (Nat.le_of_dvd hkpos hdk)).elim
  have hAll (j : Fin 3) : a j = 1 := by
    have h2 : a 0 ^ 2 = 1 := hpow 0
    have h3 : a 1 ^ 3 = 1 := hpow 1
    have h7 : a 2 ^ 7 = 1 := hpow 2
    fin_cases i
    · change a 0 = 1 at ha1
      have hh : a 1 * a 2 = 1 := by simpa only [ha1, one_mul, mul_one] using hprod
      obtain ⟨h1,h2⟩ := pair_eq_one _ _ (by decide : Nat.Coprime 3 7) h3 h7 hh
      fin_cases j <;> assumption
    · change a 1 = 1 at ha1
      have hh : a 0 * a 2 = 1 := by simpa only [ha1, one_mul, mul_one] using hprod
      obtain ⟨h0,h2⟩ := pair_eq_one _ _ (by decide : Nat.Coprime 2 7) h2 h7 hh
      fin_cases j <;> assumption
    · change a 2 = 1 at ha1
      have hh : a 0 * a 1 = 1 := by simpa only [ha1, one_mul, mul_one] using hprod
      obtain ⟨h0,h1⟩ := pair_eq_one _ _ (by decide : Nat.Coprime 2 3) h2 h3 hh
      fin_cases j <;> assumption
  have h : Subgroup.closure (Set.range M.inertia) ≤ N := (Subgroup.closure_le N).2 (by
    rintro _ ⟨j,rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp (hAll j))
  exact hN (top_unique (M.generates ▸ h))
