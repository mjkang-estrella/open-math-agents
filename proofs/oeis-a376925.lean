import OMAStatements.S_oeis_a376925

open OMA.S_oeis_a376925

namespace OMA.X_oeis_a376925

private theorem smallPrime (p : ℕ) (hp : p.Prime) (hb : p ≤ 3) : p = 2 ∨ p = 3 := by
  have := hp.two_le
  omega

private theorem primeChoice (n : ℕ) (hn : n ≠ 1) (hs : IsSmooth 3 n) :
    2 ∣ n ∨ 3 ∣ n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  rcases smallPrime p hp (hs.2 p hp hd) with rfl | rfl
  · exact Or.inl hd
  · exact Or.inr hd

private theorem noCommon {x y p : ℕ} (h : x.Coprime y) (hp : 2 ≤ p)
    (hx : p ∣ x) (hy : p ∣ y) : False := by
  have hd := Nat.dvd_gcd hx hy
  rw [h.gcd_eq_one] at hd
  have := Nat.dvd_one.mp hd
  omega

private theorem evenPow3 (b : ℕ) (h : Even b) : (3 : ZMod 8)^b = 1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk, ← two_mul, pow_mul, show (3 : ZMod 8)^2 = 1 by decide, one_pow]

private theorem oddPow3 (b : ℕ) (h : Odd b) : (3 : ZMod 8)^b = 3 := by
  obtain ⟨k,hk⟩ := h
  rw [hk, pow_add, pow_mul, show (3 : ZMod 8)^2 = 1 by decide, one_pow, one_mul, pow_one]

private theorem bigPow2 (a : ℕ) (ha : 3 ≤ a) : (2 : ZMod 8)^a = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, a = 3+k := ⟨a-3, by omega⟩
  rw [pow_add, show (2 : ZMod 8)^3 = 0 by decide, zero_mul]

private theorem aboveTwoPow (a b : ℕ) (h : 3^b = 2^a + 1) : 3^b ≤ 9 := by
  by_cases ha : 3 ≤ a
  · have h8 : (3 : ZMod 8)^b = 1 := by
      have he := congrArg (fun n : ℕ => (n : ZMod 8)) h
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, bigPow2 a ha,
        zero_add] using he
    have hb : Even b := by
      rcases Nat.even_or_odd b with hb | hb
      · exact hb
      · rw [oddPow3 b hb] at h8
        exact ((by decide : (3 : ZMod 8) ≠ 1) h8).elim
    obtain ⟨k,hk⟩ := hb
    have hk0 : k ≠ 0 := by
      rintro rfl
      norm_num at hk
      simp [hk] at h
    let q := 3^k
    have hq : 3 ≤ q := by
      change (3:ℕ)^1 ≤ 3^k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have he : q^2 = 2^a + 1 := by
      rw [hk, ← two_mul, mul_comm 2 k, pow_mul] at h
      exact h
    have hf : (q-1)*(q+1) = 2^a := by
      zify [show 1 ≤ q by omega] at he ⊢
      nlinarith
    obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro (q+1) hf)
    obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left (q-1) hf)
    have hq' : q ≤ 3 := by
      by_contra! hq'
      have hm' : 2 ≤ m := by
        by_contra! hh
        have hh' : 2^m ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hn' : 2 ≤ n := by
        by_contra! hh
        have hh' : 2^n ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h₁ : 4 ∣ q-1 := hm.symm ▸ pow_dvd_pow 2 hm'
      have h₂ : 4 ∣ q+1 := hn.symm ▸ pow_dvd_pow 2 hn'
      omega
    rw [hk, ← two_mul, mul_comm 2 k, pow_mul]
    change q^2 ≤ 9
    nlinarith
  · have hh : (2:ℕ)^a ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem aboveThreePow (a b : ℕ) (h : 2^a = 3^b + 1) : 2^a ≤ 9 := by
  have ha : a ≤ 2 := by
    by_contra! ha
    have he := congrArg (fun n : ℕ => (n : ZMod 8)) h
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, bigPow2 a ha] at he
    rcases Nat.even_or_odd b with hb | hb
    · rw [evenPow3 b hb] at he
      exact (by decide : (0 : ZMod 8) ≠ 1+1) he
    · rw [oddPow3 b hb] at he
      exact (by decide : (0 : ZMod 8) ≠ 3+1) he
  exact (Nat.pow_le_pow_right (by decide) ha).trans (by decide)

private theorem neighbors (y : ℕ) (hy : IsSmooth 3 y) (hz : IsSmooth 3 (y+1)) :
    y+1 ≤ 9 := by
  by_cases h1 : y = 1
  · omega
  have hc : y.Coprime (y+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h2 := primeChoice y h1 hy
  have h3 := primeChoice (y+1) (by have := hy.1; omega) hz
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact (noCommon hc (by decide : 2 ≤ 2) h2 h3).elim
  · have hy' := Nat.eq_prime_pow_of_unique_prime_dvd hy.1.ne' (fun {p} hp hd => by
      rcases smallPrime p hp (hy.2 p hp hd) with rfl|rfl
      · rfl
      · exact (noCommon hc (by decide : 2 ≤ 3) hd h3).elim)
    have hz' := Nat.eq_prime_pow_of_unique_prime_dvd hz.1.ne' (fun {p} hp hd => by
      rcases smallPrime p hp (hz.2 p hp hd) with rfl|rfl
      · exact (noCommon hc (by decide : 2 ≤ 2) h2 hd).elim
      · rfl)
    rw [hz']
    exact aboveTwoPow _ _ (hz'.symm.trans (congrArg (·+1) hy'))
  · have hy' := Nat.eq_prime_pow_of_unique_prime_dvd hy.1.ne' (fun {p} hp hd => by
      rcases smallPrime p hp (hy.2 p hp hd) with rfl|rfl
      · exact (noCommon hc (by decide : 2 ≤ 2) hd h3).elim
      · rfl)
    have hz' := Nat.eq_prime_pow_of_unique_prime_dvd hz.1.ne' (fun {p} hp hd => by
      rcases smallPrime p hp (hz.2 p hp hd) with rfl|rfl
      · rfl
      · exact (noCommon hc (by decide : 2 ≤ 3) h2 hd).elim)
    rw [hz']
    exact aboveThreePow _ _ (hz'.symm.trans (congrArg (·+1) hy'))
  · exact (noCommon hc (by decide : 2 ≤ 3) h2 h3).elim

end OMA.X_oeis_a376925

open OMA.X_oeis_a376925

theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := by
  have hsPow {q : ℕ} (hp : q.Prime) (hq : q ≤ 3) (n : ℕ) : IsSmooth 3 (q^n) := by
    refine ⟨pow_pos hp.pos _, ?_⟩
    intro p hpd hd
    rcases (Nat.dvd_prime hp).mp (hpd.dvd_of_dvd_pow hd) with h|h
    · exact (hpd.ne_one h).elim
    · omega
  have hN : Nat.nth Nat.Prime (2-1) = 3 := Nat.nth_prime_one_eq_three
  constructor
  · change ∃ x y : ℕ, _
    rw [hN]
    refine ⟨1,8,by decide, ⟨by decide, fun p hp hd => ?_⟩, ?_, ?_,rfl⟩
    · exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    · exact hsPow Nat.prime_two (by decide) 3
    · exact hsPow Nat.prime_three (by decide) 2
  · intro s hs
    change (∃ x y : ℕ, _) at hs
    rw [hN] at hs
    obtain ⟨x,y,hc,hx,hy,hz,rfl⟩ := hs
    have hcx : x.Coprime (x+y) := Nat.coprime_self_add_right.mpr hc
    have hcy : y.Coprime (x+y) := Nat.coprime_add_self_right.mpr hc.symm
    have hone : x=1 ∨ y=1 := by
      by_contra! h
      have hxy : x+y ≠ 1 := by have := hx.1; have := hy.1; omega
      rcases primeChoice x h.1 hx with h1|h1 <;>
        rcases primeChoice y h.2 hy with h2|h2 <;>
        rcases primeChoice (x+y) hxy hz with h3|h3 <;>
        first
        | exact noCommon hc (by decide) h1 h2
        | exact noCommon hcx (by decide) h1 h3
        | exact noCommon hcy (by decide) h2 h3
    rcases hone with rfl|rfl
    · rw [add_comm 1] at hz ⊢
      exact neighbors y hy hz
    · exact neighbors x hx hz
