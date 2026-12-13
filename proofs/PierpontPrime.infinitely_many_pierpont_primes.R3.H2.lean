import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R3

-- Step PierpontPrime.infinitely_many_pierpont_primes.R3.H2: hypothesis H2 of reduction PierpontPrime.infinitely_many_pierpont_primes.R3
-- Credit: @mjkang-estrella
-- H2 := Set.Finite {n : ℕ | (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k) ∧ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b + 1}

lemma dvd_two_three_pow_aux : ∀ (d a b : ℕ), d ∣ 2 ^ a * 3 ^ b →
    ∃ c e, d = 2 ^ c * 3 ^ e := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h
    rcases eq_or_ne d 0 with rfl | hd0
    · simp at h
    rcases eq_or_ne d 1 with rfl | hd1
    · exact ⟨0, 0, by simp⟩
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hqdvd : q ∣ 2 ^ a * 3 ^ b := dvd_trans hqd h
    have hq23 : q = 2 ∨ q = 3 := by
      rcases (hqp.dvd_mul.mp hqdvd) with h1 | h1
      · left
        have hq2 : q ∣ 2 := hqp.dvd_of_dvd_pow h1
        have hne1 : q ≠ 1 := by have := hqp.two_le; omega
        exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hne1).mp hq2).symm
      · right
        have hq3 : q ∣ 3 := hqp.dvd_of_dvd_pow h1
        have hne1 : q ≠ 1 := by have := hqp.two_le; omega
        exact ((Nat.Prime.dvd_iff_eq (by norm_num) hne1).mp hq3).symm
    rcases hq23 with rfl | rfl
    · -- q = 2
      obtain ⟨d', rfl⟩ := hqd
      have hd'pos : 0 < d' := by
        rcases eq_or_ne d' 0 with h0 | h0
        · subst h0; simp at hd0
        · omega
      have ha : a ≠ 0 := by
        intro ha0
        subst ha0
        simp only [pow_zero, one_mul] at h
        have h2 : (2 : ℕ) ∣ 3 ^ b := dvd_trans (Dvd.intro d' rfl) h
        have := Nat.prime_two.dvd_of_dvd_pow h2
        norm_num at this
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      obtain ⟨t, ht⟩ := h
      have key : 2 * (2 ^ a' * 3 ^ b) = 2 * (d' * t) := by
        calc 2 * (2 ^ a' * 3 ^ b) = 2 ^ (a' + 1) * 3 ^ b := by rw [pow_succ']; ring
          _ = 2 * d' * t := ht
          _ = 2 * (d' * t) := by ring
      have h' : d' ∣ 2 ^ a' * 3 ^ b := ⟨t, Nat.mul_left_cancel (by norm_num) key⟩
      obtain ⟨c, e, hd'⟩ := ih d' (by omega) a' b h'
      exact ⟨c + 1, e, by rw [hd', pow_succ']; ring⟩
    · -- q = 3
      obtain ⟨d', rfl⟩ := hqd
      have hd'pos : 0 < d' := by
        rcases eq_or_ne d' 0 with h0 | h0
        · subst h0; simp at hd0
        · omega
      have hb : b ≠ 0 := by
        intro hb0
        subst hb0
        simp only [pow_zero, mul_one] at h
        have h3 : (3 : ℕ) ∣ 2 ^ a := dvd_trans (Dvd.intro d' rfl) h
        have := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3
        norm_num at this
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      obtain ⟨t, ht⟩ := h
      have key : 3 * (2 ^ a * 3 ^ b') = 3 * (d' * t) := by
        calc 3 * (2 ^ a * 3 ^ b') = 2 ^ a * 3 ^ (b' + 1) := by rw [pow_succ]; ring
          _ = 3 * d' * t := ht
          _ = 3 * (d' * t) := by ring
      have h' : d' ∣ 2 ^ a * 3 ^ b' := ⟨t, Nat.mul_left_cancel (by norm_num) key⟩
      obtain ⟨c, e, hd'⟩ := ih d' (by omega) a b' h'
      exact ⟨c, e + 1, by rw [hd', pow_succ]; ring⟩

lemma dvd_two_three_pow {d a b : ℕ} (h : d ∣ 2 ^ a * 3 ^ b) :
    ∃ c e, d = 2 ^ c * 3 ^ e :=
  dvd_two_three_pow_aux d a b h

lemma three_pow_mod_eight (d : ℕ) : 3 ^ d % 8 = 1 ∨ 3 ^ d % 8 = 3 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hstep : 3 ^ (n + 1) % 8 = (3 * (3 ^ n % 8)) % 8 := by
      rw [pow_succ']; exact Nat.mul_mod 3 (3 ^ n) 8
    rw [hstep]
    rcases ih with h1 | h1 <;> rw [h1] <;> norm_num

lemma lemmaP2 {u d : ℕ} (h : 2 ^ u = 3 ^ d + 1) : u ≤ 2 := by
  by_contra hcon
  have hu3 : 3 ≤ u := by omega
  have h8dvd : (8 : ℕ) ∣ 2 ^ u := by
    have h82 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h82]; exact pow_dvd_pow 2 hu3
  have hmod0 : 2 ^ u % 8 = 0 := Nat.mod_eq_zero_of_dvd h8dvd
  have h7 : 3 ^ d % 8 = 7 := by
    have hh : (3 ^ d + 1) % 8 = 0 := by rw [← h]; exact hmod0
    have hlt : 3 ^ d % 8 < 8 := Nat.mod_lt _ (by norm_num)
    omega
  rcases three_pow_mod_eight d with h1 | h1 <;> omega

lemma lemmaP1 {f u : ℕ} (h : 3 ^ f = 2 ^ u + 1) : u ≤ 3 := by
  by_contra hcon
  have hu4 : 4 ≤ u := by omega
  -- u ≥ 4, so 16 ∣ 2^u, hence 3^f % 16 = 1
  have h16dvd : (16 : ℕ) ∣ 2 ^ u := by
    have h162 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h162]; exact pow_dvd_pow 2 hu4
  have h3f16 : 3 ^ f % 16 = 1 := by
    have hh : (2 ^ u + 1) % 16 = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h16dvd]
    rw [← h] at hh; exact hh
  -- decompose f = 4*q + r
  obtain ⟨q, r, hr, hf⟩ : ∃ q r, r < 4 ∧ f = 4 * q + r :=
    ⟨f / 4, f % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod f 4).symm⟩
  have h3fr : 3 ^ f % 16 = 3 ^ r % 16 := by
    rw [hf, pow_add, pow_mul]
    have h81 : (3 ^ 4) ^ q % 16 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [Nat.mul_mod, h81]; simp
  -- r must be 0
  have hr0 : r = 0 := by
    interval_cases r
    · rfl
    · simp at h3fr; omega
    · norm_num at h3fr; omega
    · norm_num at h3fr; omega
  have h4dvdf : 4 ∣ f := by rw [hf, hr0]; simp
  obtain ⟨g, rfl⟩ := h4dvdf
  -- 3^f % 5 = 1 but 2^u + 1 ≡ 1, so 5 ∣ 2^u, contradiction
  have h3f5 : 3 ^ (4 * g) % 5 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have h5dvd : (5 : ℕ) ∣ 2 ^ u := by
    have hh : (2 ^ u + 1) % 5 = 1 := by rw [← h]; exact h3f5
    have hlt : 2 ^ u % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have h0 : 2 ^ u % 5 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero h0
  have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5dvd
  norm_num at this

lemma eq_zero_of_pow23_odd {c d : ℕ} (h : (2 ^ c * 3 ^ d) % 2 = 1) : c = 0 := by
  by_contra hc
  have hdvd : 2 ∣ 2 ^ c * 3 ^ d := dvd_mul_of_dvd_left (dvd_pow_self 2 hc) _
  have h0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

lemma ne_zero_of_pow23_even {c d : ℕ} (h : (2 ^ c * 3 ^ d) % 2 = 0) : c ≠ 0 := by
  intro hc
  subst hc
  simp only [pow_zero, one_mul] at h
  rw [Nat.pow_mod] at h
  simp at h

lemma even_case_bound {p k a b : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkeven : Even k)
    (h : p ^ k = 2 ^ a * 3 ^ b + 1) : p ^ k ≤ 289 := by
  obtain ⟨j, hjk⟩ := hkeven
  have hj1 : 1 ≤ j := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = p ^ j := ⟨p ^ j, rfl⟩
  have hx2 : 2 ≤ x := by
    rw [hx]
    have hle : p ^ 1 ≤ p ^ j := pow_le_pow_right₀ hp.one_le hj1
    simp only [pow_one] at hle
    have := hp.two_le
    omega
  have hsq : x ^ 2 = p ^ k := by
    rw [hx, hjk, ← pow_mul]
    congr 1
    omega
  have hX : x ^ 2 = 2 ^ a * 3 ^ b + 1 := by rw [hsq]; exact h
  have hprod1 : (x - 1) * (x + 1) + 1 = x ^ 2 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    simp [pow_two]
    ring
  have hprod : (x - 1) * (x + 1) = 2 ^ a * 3 ^ b := by omega
  obtain ⟨c, d, hx1⟩ := dvd_two_three_pow ⟨x + 1, hprod.symm⟩
  obtain ⟨e, f, hx2'⟩ := dvd_two_three_pow ⟨x - 1, by rw [mul_comm (x + 1) (x - 1)]; exact hprod.symm⟩
  have hEq : 2 ^ e * 3 ^ f = 2 ^ c * 3 ^ d + 2 := by
    have hdiff : x + 1 = (x - 1) + 2 := by omega
    rw [hx2', hx1] at hdiff
    exact hdiff
  have fin : x ≤ 17 → p ^ k ≤ 289 := by
    intro hxle
    have hle := Nat.pow_le_pow_left hxle 2
    norm_num at hle
    rw [← hsq]
    exact hle
  have hd0_or_f0 : d = 0 ∨ f = 0 := by
    by_contra hcon
    have hd1 : 1 ≤ d := by omega
    have hf1 : 1 ≤ f := by omega
    have h3L : 3 ∣ 2 ^ e * 3 ^ f := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have h3R : 3 ∣ 2 ^ c * 3 ^ d := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    rw [hEq] at h3L
    have h32 : (3 : ℕ) ∣ 2 := (Nat.dvd_add_iff_right h3R).mpr h3L
    norm_num at h32
  have hxmod : x % 2 = 0 ∨ x % 2 = 1 := by
    have := Nat.mod_lt x (show 0 < 2 by norm_num)
    omega
  rcases hxmod with hx_even | hx_odd
  · -- x even: c = e = 0, so 3^f = 3^d + 2, forcing d = 0 and x = 2
    have hc0 : c = 0 := eq_zero_of_pow23_odd (by rw [← hx1]; omega)
    have he0 : e = 0 := eq_zero_of_pow23_odd (by rw [← hx2']; omega)
    subst hc0
    subst he0
    simp only [pow_zero, one_mul] at hx1 hx2' hEq
    have hd0 : d = 0 := by
      by_contra hd
      have hd1 : 1 ≤ d := by omega
      have h3d3 : 3 ≤ 3 ^ d := by
        calc (3 : ℕ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := pow_le_pow_right₀ (by norm_num) hd1
      rcases eq_or_ne f 0 with rfl | hf0
      · simp only [pow_zero] at hEq
        omega
      · have h3L : 3 ∣ 3 ^ f := dvd_pow_self 3 hf0
        have h3R : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
        rw [hEq] at h3L
        have h32 : (3 : ℕ) ∣ 2 := (Nat.dvd_add_iff_right h3R).mpr h3L
        norm_num at h32
    subst hd0
    simp only [pow_zero] at hx1
    exact fin (by omega)
  · -- x odd: c, e ≥ 1, not both ≥ 2
    have hcpos : c ≠ 0 := ne_zero_of_pow23_even (by rw [← hx1]; omega)
    have hepos : e ≠ 0 := ne_zero_of_pow23_even (by rw [← hx2']; omega)
    have hnotboth : ¬ (2 ≤ c ∧ 2 ≤ e) := by
      intro hboth
      have h4L : (4 : ℕ) ∣ 2 ^ e * 3 ^ f := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hboth.2) _
      have h4R : (4 : ℕ) ∣ 2 ^ c * 3 ^ d := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hboth.1) _
      rw [hEq] at h4L
      have h42 : (4 : ℕ) ∣ 2 := (Nat.dvd_add_iff_right h4R).mpr h4L
      norm_num at h42
    rcases hd0_or_f0 with rfl | rfl
    · -- d = 0: x - 1 = 2^c
      simp only [pow_zero, mul_one] at hx1 hEq
      rcases eq_or_ne c 1 with rfl | hc1
      · simp only [pow_one] at hx1
        exact fin (by omega)
      · have hc2 : 2 ≤ c := by omega
        have he1 : e = 1 := by
          have hne2 : ¬ 2 ≤ e := fun he2 => hnotboth ⟨hc2, he2⟩
          omega
        subst he1
        simp only [pow_one] at hx2' hEq
        have hP1eq : 3 ^ f = 2 ^ (c - 1) + 1 := by
          have hcc : 2 ^ c = 2 * 2 ^ (c - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ c by omega)]
          omega
        have hle3 := lemmaP1 hP1eq
        have hle16 : 2 ^ c ≤ 16 := by
          have hle : 2 ^ c ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at hle
          exact hle
        exact fin (by omega)
    · -- f = 0: x + 1 = 2^e
      simp only [pow_zero, mul_one] at hx2' hEq
      rcases eq_or_ne e 1 with rfl | he1
      · simp only [pow_one] at hx2'
        exfalso
        omega
      · have he2 : 2 ≤ e := by omega
        have hc1 : c = 1 := by
          have hne2 : ¬ 2 ≤ c := fun hc2 => hnotboth ⟨hc2, he2⟩
          omega
        subst hc1
        simp only [pow_one] at hx1 hEq
        have hP2eq : 2 ^ (e - 1) = 3 ^ d + 1 := by
          have hee : 2 ^ e = 2 * 2 ^ (e - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ e by omega)]
          omega
        have hle2 := lemmaP2 hP2eq
        have hle8 : 2 ^ e ≤ 8 := by
          have hle : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at hle
          exact hle
        exact fin (by omega)

lemma geom_aux {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) * (p - 1) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : p ^ n * (p - 1) + p ^ n = p ^ n * p := by
      calc p ^ n * (p - 1) + p ^ n = p ^ n * ((p - 1) + 1) := by ring
        _ = p ^ n * p := by rw [Nat.sub_add_cancel hp]
    calc ((∑ i ∈ Finset.range n, p ^ i) + p ^ n) * (p - 1) + 1
        = (∑ i ∈ Finset.range n, p ^ i) * (p - 1) + (p ^ n * (p - 1) + 1) := by ring
      _ = p ^ n * p := by omega
      _ = p ^ (n + 1) := (pow_succ p n).symm

lemma geom_mod_two {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, p ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpk : p ^ k % 2 = 1 := by
      rw [Nat.pow_mod, hp]; simp
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpk]
    omega

lemma geom_mod_three_one {p : ℕ} (hp : p % 3 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, p ^ i) % 3 = k % 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpk : p ^ k % 3 = 1 := by
      rw [Nat.pow_mod, hp]; simp
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpk]
    omega

lemma pow_mod_three_of_odd {p k : ℕ} (hp : p % 3 = 2) (hkodd : Odd k) :
    p ^ k % 3 = 2 := by
  obtain ⟨t, hk⟩ := hkodd
  have h1 : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have hexp : p ^ (2 * t + 1) = p * (p ^ 2) ^ t := by
    rw [pow_add, pow_mul]; ring
  rw [hk, hexp, Nat.mul_mod, Nat.pow_mod, h1, hp]
  simp

lemma cube_pred_mul {y : ℕ} (hy : 1 ≤ y) : (y - 1) * (y ^ 2 + y + 1) + 1 = y ^ 3 := by
  cases y with
  | zero => exfalso; omega
  | succ z =>
    simp only [Nat.succ_sub_one]
    ring

lemma odd_case_false {p k a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hk2 : 2 ≤ k) (hkodd : Odd k) (h : p ^ k = 2 ^ a * 3 ^ b + 1) : False := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  set Φ := ∑ i ∈ Finset.range k, p ^ i with hΦdef
  have hgeom : Φ * (p - 1) + 1 = p ^ k := geom_aux hp.pos k
  have hΦdvd : Φ ∣ 2 ^ a * 3 ^ b := by
    have h1 : Φ * (p - 1) = 2 ^ a * 3 ^ b := by omega
    exact ⟨p - 1, h1.symm⟩
  obtain ⟨c, e, hΦeq⟩ := dvd_two_three_pow hΦdvd
  have hk2mod : k % 2 = 1 := Nat.odd_iff.mp hkodd
  have hΦodd : Φ % 2 = 1 := by
    rw [hΦdef, geom_mod_two hpodd k]
    exact hk2mod
  have hc0 : c = 0 := eq_zero_of_pow23_odd (by rw [← hΦeq]; exact hΦodd)
  subst hc0
  simp only [pow_zero, one_mul] at hΦeq
  have hΦgt1 : 1 < Φ := by
    rw [hΦdef]
    have hmem : k - 1 ∈ Finset.range k := by
      rw [Finset.mem_range]; omega
    have hle : p ^ (k - 1) ≤ ∑ i ∈ Finset.range k, p ^ i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (p ^ i)) hmem
    have hple : p ≤ p ^ (k - 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k - 1) := pow_le_pow_right₀ hp.one_le (by omega)
    have hptwo := hp.two_le
    omega
  have he1 : 1 ≤ e := by
    by_contra hcon
    have he0 : e = 0 := by omega
    subst he0
    simp only [pow_zero] at hΦeq
    omega
  have h3Φ : 3 ∣ Φ := by
    rw [hΦeq]; exact dvd_pow_self 3 (by omega)
  have hp3mod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt := Nat.mod_lt p (show 0 < 3 by norm_num)
    have hne : p % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hpeq : p = 3 :=
        (Nat.Prime.dvd_iff_eq hp (show (3 : ℕ) ≠ 1 by norm_num)).mp h3dvd
      exact hp3 hpeq
    omega
  rcases hp3mod with hp31 | hp32
  · -- p % 3 = 1: then 3 ∣ k, write k = 3m, y = p^m, and get a contradiction mod 9
    have hΦmod3 : Φ % 3 = k % 3 := by
      rw [hΦdef]; exact geom_mod_three_one hp31 k
    have hkmod3 : k % 3 = 0 := by
      have h0 : Φ % 3 = 0 := Nat.mod_eq_zero_of_dvd h3Φ
      omega
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hkmod3
    have hm1 : 1 ≤ m := by omega
    set y := p ^ m with hydef
    have hy2 : 2 ≤ y := by
      rw [hydef]
      have hle : p ^ 1 ≤ p ^ m := pow_le_pow_right₀ hp.one_le hm1
      simp only [pow_one] at hle
      have hptwo := hp.two_le
      omega
    have hy3eq : y ^ 3 = p ^ (3 * m) := by
      rw [hydef, ← pow_mul]
      congr 1
      omega
    have hydvd : y ^ 2 + y + 1 ∣ 2 ^ a * 3 ^ b := by
      refine ⟨y - 1, ?_⟩
      have hc := cube_pred_mul (show 1 ≤ y by omega)
      rw [mul_comm (y ^ 2 + y + 1) (y - 1)]
      omega
    have hyodd : (y ^ 2 + y + 1) % 2 = 1 := by
      have hy2mod : y % 2 = 1 := by
        rw [hydef, Nat.pow_mod, hpodd]; simp
      have hsqmod : y ^ 2 % 2 = 1 := by
        rw [Nat.pow_mod, hy2mod]
      omega
    obtain ⟨c, g, hy3pow⟩ := dvd_two_three_pow hydvd
    have hc0' : c = 0 := eq_zero_of_pow23_odd (by rw [← hy3pow]; exact hyodd)
    subst hc0'
    simp only [pow_zero, one_mul] at hy3pow
    have h9 : ¬ 9 ∣ y ^ 2 + y + 1 := by
      intro hdvd9
      have h0 : (y ^ 2 + y + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd hdvd9
      have hme : (y ^ 2 + y + 1) % 9 = ((y % 9) ^ 2 + (y % 9) + 1) % 9 := by
        have h1 : y ≡ y % 9 [MOD 9] := (Nat.mod_modEq y 9).symm
        exact ((h1.pow 2).add h1).add (Nat.ModEq.refl 1)
      rw [hme] at h0
      obtain ⟨r, hr9, h0'⟩ : ∃ r, r < 9 ∧ (r ^ 2 + r + 1) % 9 = 0 :=
        ⟨y % 9, Nat.mod_lt _ (by norm_num), h0⟩
      interval_cases r <;> norm_num at h0'
    have hg1 : g ≤ 1 := by
      by_contra hcon
      have hg2 : 2 ≤ g := by omega
      have h9dvd : 9 ∣ y ^ 2 + y + 1 := by
        have h9eq : (9 : ℕ) = 3 ^ 2 := by norm_num
        rw [h9eq, hy3pow]
        exact pow_dvd_pow 3 hg2
      exact h9 h9dvd
    have hle3 : y ^ 2 + y + 1 ≤ 3 := by
      rw [hy3pow]
      calc 3 ^ g ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hg1
        _ = 3 := by norm_num
    have hge : 4 ≤ y ^ 2 := by
      have hle := Nat.pow_le_pow_left hy2 2
      norm_num at hle
      exact hle
    omega
  · -- p % 3 = 2: then 3 ∤ p^k - 1, contradicting 3 ∣ Φ
    have hpkmod : p ^ k % 3 = 2 := pow_mod_three_of_odd hp32 hkodd
    have h3pk1 : ¬ 3 ∣ p ^ k - 1 := by
      intro hdvd
      have h0 : (p ^ k - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hpkpos : 0 < p ^ k := pow_pos hp.pos k
      omega
    have h3prod : 3 ∣ Φ * (p - 1) := dvd_mul_of_dvd_left h3Φ _
    have heq : Φ * (p - 1) = p ^ k - 1 := by omega
    rw [heq] at h3prod
    exact h3pk1 h3prod

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3.H2 := by
  refine (Set.finite_Iic 289).subset ?_
  intro n hn
  obtain ⟨⟨p, k, hp, hk2, rfl⟩, a, b, hab⟩ := hn
  show p ^ k ≤ 289
  rcases eq_or_ne p 2 with rfl | hp2
  · -- p = 2
    have ha0 : a = 0 := by
      by_contra ha
      have hodd : (2 ^ a * 3 ^ b) % 2 = 1 := by
        have h2k : (2 : ℕ) ^ k % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
        omega
      have hdvd : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _
      have h0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    subst ha0
    simp only [pow_zero, one_mul] at hab
    have hkle := lemmaP2 hab
    have hle : 2 ^ k ≤ 4 := by
      have hle1 : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hkle
      norm_num at hle1
      exact hle1
    omega
  rcases eq_or_ne p 3 with rfl | hp3
  · -- p = 3
    have hb0 : b = 0 := by
      by_contra hb
      have hmod0 : (3 : ℕ) ^ k % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      have hX : (2 ^ a * 3 ^ b) % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self 3 hb) _)
      have hmod1 : (3 : ℕ) ^ k % 3 = 1 := by omega
      omega
    subst hb0
    simp only [pow_zero, mul_one] at hab
    have ha0 : a ≠ 0 := by
      intro ha
      subst ha
      simp only [pow_zero] at hab
      have hdvd : (3 : ℕ) ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      rw [hab] at hdvd
      norm_num at hdvd
    have hale := lemmaP1 hab
    have hle : 2 ^ a ≤ 8 := by
      have hle1 : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hale
      norm_num at hle1
      exact hle1
    omega
  · -- p ≥ 5: split on the parity of k
    rcases Nat.even_or_odd k with hkeven | hkodd
    · exact even_case_bound hp hk2 hkeven hab
    · exact (odd_case_false hp hp2 hp3 hk2 hkodd hab).elim
