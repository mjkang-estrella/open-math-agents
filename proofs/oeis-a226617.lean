import OMAStatements.S_oeis_a226617

namespace OMA.X_oeis_a226617

open OMA.S_oeis_a226617

lemma pow2_split (a : ℕ) (ha : 0 < a) : 2 ^ a = 2 * 2 ^ (a - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma stepA (n t k : ℕ) (hk : k + 1 = 2 ^ n * t) (hko : k % 2 = 1) :
    ∀ j, j ≤ n → (T k)^[j] 1 + k = 3 ^ j * 2 ^ (n - j) * t ∧ (j < n → (T k)^[j] 1 % 2 = 1) := by
  intro j
  induction j with
  | zero => intro _; refine ⟨by simp; omega, fun _ => by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, -⟩ := ih (by omega)
    set x := (T k)^[j] 1 with hxdef
    set c := 3 ^ j * 2 ^ (n - j - 1) * t with hc
    have h2 : x + k = 2 * c := by
      rw [h1, hc, pow2_split (n - j) (by omega)]
      ring
    have hxo : x % 2 = 1 := by omega
    have hT : T k x = (3 * x + k) / 2 := by simp [T, hxo]
    refine ⟨?_, fun _ => ?_⟩
    · rw [Function.iterate_succ_apply', ← hxdef, hT]
      have : 3 ^ (j + 1) * 2 ^ (n - (j + 1)) * t = 3 * c := by
        rw [hc, pow_succ]
        have : n - (j + 1) = n - j - 1 := by omega
        rw [this]
        ring
      rw [this]
      omega
    · obtain ⟨h3, -⟩ := ih (by omega)
      have h4 : (T k)^[j + 1] 1 + k = 3 ^ (j + 1) * 2 ^ (n - (j + 1)) * t := by
        rw [Function.iterate_succ_apply', ← hxdef, hT]
        have : 3 ^ (j + 1) * 2 ^ (n - (j + 1)) * t = 3 * c := by
          rw [hc, pow_succ]
          have : n - (j + 1) = n - j - 1 := by omega
          rw [this]
          ring
        rw [this]
        omega
      have : 3 ^ (j + 1) * 2 ^ (n - (j + 1)) * t = 2 * (3 ^ (j + 1) * 2 ^ (n - (j + 1) - 1) * t) := by
        rw [pow2_split (n - (j + 1)) (by omega)]
        ring
      omega

lemma stepC (n m k : ℕ) (hn : (T k)^[n] 1 = 2 ^ m) :
    ∀ i, i ≤ m → (T k)^[i + n] 1 = 2 ^ (m - i) := by
  intro i
  induction i with
  | zero => intro _; simpa using hn
  | succ i ih =>
    intro hi
    have e : i + 1 + n = (i + n) + 1 := by omega
    rw [e, Function.iterate_succ_apply', ih (by omega)]
    have : m - i = (m - (i + 1)) + 1 := by omega
    rw [this, pow_succ]
    simp [T]

lemma three_pow_gt (j n : ℕ) (hj : 0 < j) (hjn : j ≤ n) : 2 ^ n < 3 ^ j * 2 ^ (n - j) := by
  have h1 : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h2 : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  rw [h2]
  exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)

end OMA.X_oeis_a226617

open OMA.S_oeis_a226617 OMA.X_oeis_a226617 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226617.main := by
  intro n hn
  set D := 3 ^ n - 2 ^ n with hD
  have h23 : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hDpos : 0 < D := by omega
  have hDodd : D % 2 = 1 := by
    have a : 3 ^ n % 2 = 1 := by rw [Nat.pow_mod]; simp
    have b : 2 ^ n % 2 = 0 := by
      have : n = (n - 1) + 1 := by omega
      rw [this, pow_succ]; simp
    omega
  set m := Nat.totient D with hm
  have hmpos : 0 < m := Nat.totient_pos.2 hDpos
  have hcop : Nat.Coprime 2 D := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.2 hDodd
  have hmod : 2 ^ m ≡ 1 [MOD D] := Nat.ModEq.pow_totient hcop
  have hdvd : D ∣ 2 ^ m - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).1 hmod.symm
  obtain ⟨t, ht⟩ := hdvd
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hmpos
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at ht; omega
    · exact h
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hge : 2 ≤ 2 ^ n * t := le_trans h2n (Nat.le_mul_of_pos_right _ htpos)
  set k := 2 ^ n * t - 1 with hkdef
  have hk : k + 1 = 2 ^ n * t := by omega
  have hko : k % 2 = 1 := by
    have : 2 ^ n * t = 2 * (2 ^ (n - 1) * t) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    omega
  have h3t : 3 ^ n * t = 2 ^ m + k := by
    have : 3 ^ n * t = D * t + 2 ^ n * t := by
      rw [hD, Nat.sub_mul]
      have : 2 ^ n * t ≤ 3 ^ n * t := Nat.mul_le_mul_right _ h23.le
      omega
    rw [this, ← ht]
    omega
  have A := stepA n t k hk hko
  have hn' : (T k)^[n] 1 = 2 ^ m := by
    have := (A n le_rfl).1
    simp at this
    omega
  have C := stepC n m k hn'
  have hP : (T k)^[m + n] 1 = 1 := by simpa using C m le_rfl
  have hper : Function.IsPeriodicPt (T k) (m + n) 1 := hP
  have hne : ∀ j, 0 < j → j < m + n → (T k)^[j] 1 ≠ 1 := by
    intro j hj0 hj
    by_cases hjn : j < n
    · have h1 := (A j hjn.le).1
      have h2 := three_pow_gt j n hj0 hjn.le
      have h3 : 2 ^ n * t < 3 ^ j * 2 ^ (n - j) * t := Nat.mul_lt_mul_of_pos_right h2 htpos
      omega
    · have e : j = (j - n) + n := by omega
      rw [e, C (j - n) (by omega)]
      have : 2 ≤ 2 ^ (m - (j - n)) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m - (j - n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hmin : Function.minimalPeriod (T k) 1 = m + n := by
    have hle := hper.minimalPeriod_le (by omega)
    have hpos := hper.minimalPeriod_pos (by omega)
    by_contra hneq
    exact hne _ hpos (by omega) (Function.iterate_minimalPeriod)
  refine ⟨k, Nat.odd_iff.2 hko, by omega, ?_⟩
  rw [hmin]
  have : (Finset.range (m + n)).filter (fun i => Odd ((T k)^[i] 1)) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hodd⟩
      by_contra hin
      have e : i = (i - n) + n := by omega
      rw [e, C (i - n) (by omega), Nat.odd_iff] at hodd
      have : 2 ^ (m - (i - n)) % 2 = 0 := by
        rw [pow2_split _ (by omega)]; simp
      omega
    · intro hi
      exact ⟨by omega, Nat.odd_iff.2 ((A i hi.le).2 hi)⟩
  rw [this, Finset.card_range]
