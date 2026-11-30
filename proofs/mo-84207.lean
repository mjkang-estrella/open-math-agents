import OMAStatements.S_mo_84207

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  classical
  by_contra! h
  let part (a : ℕ) := a / 2 ^ a.factorization 2
  let key (a : ℕ) := part a / 2
  have hodd (a : ℕ) (ha : a ∈ S) : part a % 2 = 1 := by
    have ha0 := (mem_Icc.mp (hS ha)).1
    have ho := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
    change ¬ 2 ∣ part a at ho
    omega
  have hdecomp (a : ℕ) : 2 ^ a.factorization 2 * part a = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  have hmap : Set.MapsTo key (↑S : Set ℕ) (↑(range ((n + 1) / 2)) : Set ℕ) := by
    intro a ha
    have han := (mem_Icc.mp (hS ha)).2
    have hpa : part a ≤ a := Nat.div_le_self _ _
    have hodd' := hodd a ha
    exact mem_range.mpr (by dsimp [key]; omega)
  have hinj : (↑S : Set ℕ).InjOn key := by
    intro a ha b hb hab
    have ho1 := hodd a ha
    have ho2 := hodd b hb
    have hpart : part a = part b := by dsimp [key] at hab; omega
    rcases le_total (a.factorization 2) (b.factorization 2) with hle | hle
    · have hd : a ∣ b := by
        rw [← hdecomp a, ← hdecomp b, hpart]
        exact mul_dvd_mul_right (pow_dvd_pow 2 hle) _
      by_contra he
      exact h a ha b hb he hd
    · have hd : b ∣ a := by
        rw [← hdecomp a, ← hdecomp b, hpart]
        exact mul_dvd_mul_right (pow_dvd_pow 2 hle) _
      by_contra he
      exact h b hb a ha (Ne.symm he) hd
  have hle := card_le_card_of_injOn key hmap hinj
  simp only [card_range] at hle
  exact (not_le_of_gt hcard) hle
