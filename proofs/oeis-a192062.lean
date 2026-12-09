import OMAStatements.S_oeis_a192062

open scoped BigOperators
open Polynomial
open OMA.S_oeis_a192062

private theorem powerRec {r u : ℝ} (hu : u ^ 2 = r * u + 1) (n : ℕ) :
    u ^ (n + 2) = r * u ^ (n + 1) + u ^ n := by
  rw [pow_add, hu, pow_succ]
  ring

private theorem traces (j : ℕ) {r u v : ℝ} (hr : r ^ 2 = (j : ℝ))
    (huv : u + v = r) (hu : u ^ 2 = r * u + 1) (hv : v ^ 2 = r * v + 1) (n : ℕ) :
    u ^ n + v ^ n = (if n % 2 = 0 then 1 else r) * (A j n : ℝ) ∧
    u ^ n - v ^ n = (u - v) * (if n % 2 = 0 then r else 1) * (T j n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A, T]
  | one => simp [A, T, huv]
  | more n ih₀ ih₁ =>
    have h₂ : (n + 2) % 2 = n % 2 := by omega
    have hs : u ^ (n + 2) + v ^ (n + 2) =
        r * (u ^ (n + 1) + v ^ (n + 1)) + (u ^ n + v ^ n) := by
      rw [powerRec hu n, powerRec hv n]
      ring
    have hd : u ^ (n + 2) - v ^ (n + 2) =
        r * (u ^ (n + 1) - v ^ (n + 1)) + (u ^ n - v ^ n) := by
      rw [powerRec hu n, powerRec hv n]
      ring
    rw [hs, hd, ih₀.1, ih₀.2, ih₁.1, ih₁.2, h₂, A, T]
    push_cast
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp only [h, h', if_true, if_false, one_mul, ← hr]
      constructor <;> ring
    · have h' : (n + 1) % 2 = 0 := by omega
      simp only [h, h', if_true, if_false, one_mul, ← hr]
      constructor <;> ring

private theorem zeroCol (n : ℕ) :
    T 0 (2 * n) = n ∧ T 0 (2 * n + 1) = 1 ∧
      A 0 (2 * n) = 2 ∧ A 0 (2 * n + 1) = 2 * (n : ℤ) + 1 := by
  induction n with
  | zero => norm_num [T, A]
  | succ n ih =>
    have he : 2 * (n + 1) = 2 * n + 2 := by omega
    have ho : 2 * n + 2 + 1 = (2 * n + 1) + 2 := by omega
    have hme : (2 * n) % 2 = 0 := by omega
    have hmo : (2 * n + 1) % 2 ≠ 0 := by omega
    have hs : 2 * n + 1 + 1 = 2 * n + 2 := by omega
    have te : T 0 (2 * n + 2) = (n : ℤ) + 1 := by
      rw [T, if_pos hme, ih.2.1, ih.1]
      ring
    have ae : A 0 (2 * n + 2) = 2 := by
      rw [A, if_pos hme, ih.2.2.1]
      norm_num
    have tOdd : T 0 ((2 * n + 1) + 2) = 1 := by
      rw [T, if_neg hmo, hs, ih.2.1]
      norm_num
    have ao : A 0 ((2 * n + 1) + 2) = 2 * (n : ℤ) + 3 := by
      rw [A, if_neg hmo, hs, ae, ih.2.2.2]
      ring
    rw [he, ho, te, ae, tOdd, ao]
    norm_num [Nat.cast_succ]; ring_nf

private theorem reverseProduct (s : Finset ℕ) (f : ℕ → ℤ[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, ← C_1, reverse_C]
  | insert a s ha ih => simp [ha, ih]

private theorem reverseCyclo (m : ℕ) (hm : 1 < m) :
    (cyclotomic m ℤ).reverse = cyclotomic m ℤ := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hp : 0 < m := by omega
    let s := m.properDivisors.erase 1
    have h1 : 1 ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hm⟩
    have hnon : m ∉ m.properDivisors := by simp
    have heq : (X ^ m - 1 : ℤ[X]) =
        cyclotomic m ℤ * ((X - 1) * ∏ i ∈ s, cyclotomic i ℤ) := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp,
        ← Nat.insert_self_properDivisors hp.ne', Finset.prod_insert hnon,
        ← Finset.insert_erase h1, Finset.prod_insert (Finset.notMem_erase _ _),
        cyclotomic_one]
    have hrs : (∏ i ∈ s, cyclotomic i ℤ).reverse = ∏ i ∈ s, cyclotomic i ℤ := by
      rw [reverseProduct]
      refine Finset.prod_congr rfl fun a ha => ?_
      obtain ⟨hn, hd⟩ := Finset.mem_erase.mp ha
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
      exact ih a hlt (by have := Nat.pos_of_dvd_of_pos hdiv hp; omega)
    have hr (k : ℕ) : (X ^ k - 1 : ℤ[X]).reverse = -(X ^ k - 1) := by
      rw [sub_eq_add_neg, ← C_1, ← C_neg, reverse_add_C]
      have hxp : (X ^ k : ℤ[X]).reverse = 1 := by
        simpa [mul_one] using (reverse_X_pow_mul (1 : ℤ[X]) k).trans
          (show (1 : ℤ[X]).reverse = 1 by rw [← C_1, reverse_C])
      rw [hxp, natDegree_X_pow, C_neg, C_1]
      ring
    have hr1 : (X - 1 : ℤ[X]).reverse = -(X - 1) := by simpa using hr 1
    have hrEq := congrArg Polynomial.reverse heq
    rw [hr m, reverse_mul_of_domain, reverse_mul_of_domain, hr1, hrs, heq] at hrEq
    simp only [neg_mul, mul_neg, neg_inj] at hrEq
    have hne : (X - 1) * ∏ i ∈ s, cyclotomic i ℤ ≠ 0 := by
      exact mul_ne_zero (X_sub_C_ne_zero 1) (Finset.prod_ne_zero_iff.mpr
        fun i _ => (cyclotomic.monic i ℤ).ne_zero)
    exact (mul_right_cancel₀ hne hrEq).symm

private noncomputable def homogeneous (m : ℕ) (a b : ℝ) : ℝ :=
  b ^ (cyclotomic m ℤ).natDegree * aeval (a / b) (cyclotomic m ℤ)

private theorem homogeneousTwo {a b : ℝ} (hb : b ≠ 0) :
    homogeneous 2 a b = a + b := by
  unfold homogeneous
  rw [natDegree_cyclotomic]
  norm_num [cyclotomic_two]
  field_simp

private theorem homogeneousExpand {m p : ℕ} (hp : p.Prime) (hf : ¬p ∣ m)
    (a b : ℝ) :
    homogeneous m (a ^ p) (b ^ p) = homogeneous m a b * homogeneous (m * p) a b := by
  let f := cyclotomic m ℤ
  let g := cyclotomic (m * p) ℤ
  have hpoly : expand ℤ p f = g * f := cyclotomic_expand_eq_cyclotomic_mul hp hf ℤ
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [natDegree_expand, natDegree_mul (cyclotomic.monic _ ℤ).ne_zero
    (cyclotomic.monic _ ℤ).ne_zero] at hdeg
  have he := congrArg (fun (q : ℤ[X]) => aeval (a / b) q) hpoly
  simp only [expand_aeval, map_mul] at he
  change (b ^ p) ^ f.natDegree * aeval (a ^ p / b ^ p) f =
    (b ^ f.natDegree * aeval (a / b) f) * (b ^ g.natDegree * aeval (a / b) g)
  rw [← div_pow, he, ← pow_mul, mul_comm p, hdeg, pow_add]
  ring

private theorem homogeneousInteger {m : ℕ} (hm : 2 < m) (a b : ℝ) (hb : b ≠ 0)
    (w : ℤ) (hw : (w : ℝ) = a * b) (z : ℕ → ℤ)
    (hz : ∀ i, (z i : ℝ) = a ^ (2 * i) + b ^ (2 * i)) :
    ∃ q : ℤ, (q : ℝ) = homogeneous m a b := by
  let f := cyclotomic m ℤ
  have hr : f.reverse = f := reverseCyclo m (by omega)
  obtain ⟨k, hk⟩ := Nat.totient_even hm
  have hd : f.natDegree = 2 * k := by
    rw [show f = cyclotomic m ℤ from rfl, natDegree_cyclotomic, hk]
    omega
  -- Pair the coefficients at i and 2*k-i and keep the middle term.
  let term (i : ℕ) : ℝ := (f.coeff i : ℝ) * a ^ i * b ^ (2 * k - i)
  have hsum : homogeneous m a b = ∑ i ∈ Finset.range (2 * k + 1), term i := by
    change b ^ f.natDegree * aeval (a / b) f = _
    rw [aeval_def, eval₂_eq_sum_range, Finset.mul_sum, hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : i ≤ 2 * k := by simpa [Finset.mem_range] using hi
    have hbpow : b ^ (2 * k) = b ^ i * b ^ (2 * k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hki]
    rw [div_pow, hbpow]
    dsimp [term]
    change b ^ i * b ^ (2 * k - i) * ((f.coeff i : ℝ) * (a ^ i / b ^ i)) = _
    field_simp
  have hsym {i : ℕ} (hi : i ≤ 2 * k) : f.coeff (2 * k - i) = f.coeff i := by
    rw [← hd, ← revAt_le (show i ≤ f.natDegree by simpa [hd] using hi),
      ← coeff_reverse, hr]
  have hsplit : (∑ i ∈ Finset.range (2 * k + 1), term i) =
      term k + ∑ i ∈ Finset.range k, (term i + term (2 * k - i)) := by
    rw [show 2 * k + 1 = (k + 1) + k by omega, Finset.sum_range_add,
      Finset.sum_range_succ, ← Finset.sum_range_reflect (fun i => term (k + 1 + i)) k,
      Finset.sum_add_distrib]
    have hmirror : (∑ i ∈ Finset.range k, term (k + 1 + (k - 1 - i))) =
        ∑ i ∈ Finset.range k, term (2 * k - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [hmirror]
    abel
  refine ⟨f.coeff k * w ^ k +
    ∑ i ∈ Finset.range k, f.coeff i * w ^ i * z (k - i), ?_⟩
  rw [hsum, hsplit]
  push_cast
  congr 1
  · simp only [term, hw, mul_pow]
    rw [show 2 * k - k = k by omega]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    dsimp [term]
    rw [hsym (by omega), hw, hz, mul_pow,
      show 2 * k - (2 * k - i) = i by omega,
      show 2 * k - i = i + 2 * (k - i) by omega, pow_add, pow_add]
    ring

private theorem roots (j : ℕ) :
    ∃ u v : ℝ, u + v = Real.sqrt j ∧ u * v = -1 ∧ u ≠ v := by
  let r := Real.sqrt j
  let s := Real.sqrt ((j : ℝ) + 4)
  have hr : r ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  have hs : s ^ 2 = (j : ℝ) + 4 := Real.sq_sqrt (by positivity)
  have hp : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨(r + s) / 2, (r - s) / 2, ?_, ?_, ?_⟩
  · change (r + s) / 2 + (r - s) / 2 = r
    ring
  · linear_combination (hr - hs) / 4
  · intro he
    linarith

private theorem doublingPositive {j : ℕ} (hj : 0 < j) (n : ℕ) :
    T j (2 * n) = A j n * T j n := by
  obtain ⟨u, v, hs, hp, hne⟩ := roots j
  let r := Real.sqrt j
  have hr : r ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  have hp' : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hj)
  have hu : u ^ 2 = r * u + 1 := by linear_combination u * hs - hp
  have hv : v ^ 2 = r * v + 1 := by linear_combination v * hs - hp
  have htr := traces j hr hs hu hv
  have he : (2 * n) % 2 = 0 := by omega
  have hdiff := (htr (2 * n)).2
  simp only [he, if_true] at hdiff
  have hf : u ^ (2 * n) - v ^ (2 * n) =
      (u - v) * r * ((A j n : ℝ) * (T j n : ℝ)) := by
    rw [show 2 * n = n * 2 by omega, pow_mul, pow_mul]
    calc
      (u ^ n) ^ 2 - (v ^ n) ^ 2 = (u ^ n + v ^ n) * (u ^ n - v ^ n) := by ring
      _ = _ := by rw [(htr n).1, (htr n).2]; split_ifs <;> ring
  exact_mod_cast mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hne) hp'.ne')
    (hdiff.symm.trans hf)

private noncomputable def stageIndex (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (k + 1), Nat.nth Nat.Prime i

private theorem stageIndexZero : stageIndex 0 = 2 := by
  simp [stageIndex, Nat.nth_prime_zero_eq_two]

private theorem stageIndexSucc (k : ℕ) :
    stageIndex (k + 1) = stageIndex k * Nat.nth Nat.Prime (k + 1) := by
  exact Finset.prod_range_succ _ _

private theorem stageIndexLarge (k : ℕ) : 2 < stageIndex (k + 1) := by
  induction k with
  | zero => rw [stageIndexSucc, stageIndexZero, Nat.nth_prime_one_eq_three]; decide
  | succ k ih =>
    rw [stageIndexSucc]
    exact ih.trans_le (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime _).pos)

private theorem stageFresh (k : ℕ) : ¬ Nat.nth Nat.Prime (k + 1) ∣ stageIndex k := by
  intro hd
  have hp := Nat.prime_nth_prime (k + 1)
  obtain ⟨i, hi, hf⟩ := (hp.prime.dvd_finsetProd_iff (Nat.nth Nat.Prime)).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime i)).1 hf
  have hidx := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have := Finset.mem_range.mp hi
  omega

private theorem primeChainPositive {j : ℕ} (hj : 0 < j) :
    ∃ Q : ℕ → ℕ → ℤ, (∀ n, Q 0 n = A j n) ∧
      ∀ k n, Q k (Nat.nth Nat.Prime (k + 1) * n) = Q k n * Q (k + 1) n := by
  obtain ⟨u, v, hs, hp, _⟩ := roots j
  let r := Real.sqrt j
  have hr : r ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hj)
  have hnv : v ≠ 0 := by intro h; simp [h] at hp
  have hu : u ^ 2 = r * u + 1 := by linear_combination u * hs - hp
  have hv : v ^ 2 = r * v + 1 := by linear_combination v * hs - hp
  have htr := traces j hr hs hu hv
  have hint (k n : ℕ) : ∃ q : ℤ, (q : ℝ) =
      homogeneous (stageIndex (k + 1)) (u ^ n) (v ^ n) := by
    refine homogeneousInteger (stageIndexLarge k) _ _ (pow_ne_zero n hnv) ((-1) ^ n)
      ?_ (fun i => A j (2 * (n * i))) ?_
    · push_cast
      rw [← mul_pow, hp]
    · intro i
      have he : (2 * (n * i)) % 2 = 0 := by omega
      simpa only [he, if_true, one_mul, ← pow_mul, Nat.mul_left_comm n 2] using
        (htr (2 * (n * i))).1.symm
  choose q hq using hint
  -- Stage zero includes the parity-dependent normalization of the trace.
  let Q : ℕ → ℕ → ℤ
    | 0 => A j
    | k + 1 => q k
  refine ⟨Q, fun _ => rfl, ?_⟩
  intro k n
  cases k with
  | zero =>
    have hh := homogeneousExpand (Nat.prime_nth_prime 1) (stageFresh 0) (u ^ n) (v ^ n)
    rw [← stageIndexSucc, stageIndexZero, Nat.nth_prime_one_eq_three,
      homogeneousTwo (pow_ne_zero _ (pow_ne_zero _ hnv)),
      homogeneousTwo (pow_ne_zero _ hnv), ← hq 0 n] at hh
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 3, (htr _).1, (htr n).1,
      show (3 * n) % 2 = n % 2 by omega, mul_assoc] at hh
    have hcoeff : (if n % 2 = 0 then 1 else r) ≠ 0 := by split_ifs <;> positivity
    change A j (Nat.nth Nat.Prime 1 * n) = A j n * q 0 n
    rw [Nat.nth_prime_one_eq_three]
    exact_mod_cast mul_left_cancel₀ hcoeff hh
  | succ k =>
    change q k (Nat.nth Nat.Prime (k + 1 + 1) * n) = q k n * q (k + 1) n
    have hh := homogeneousExpand (Nat.prime_nth_prime (k + 1 + 1))
      (stageFresh (k + 1)) (u ^ n) (v ^ n)
    rw [← stageIndexSucc, ← pow_mul, ← pow_mul,
      Nat.mul_comm n (Nat.nth Nat.Prime (k + 1 + 1)), ← hq, ← hq, ← hq] at hh
    exact_mod_cast hh

private theorem zeroA (n : ℕ) : A 0 n = if n % 2 = 0 then 2 else (n : ℤ) := by
  have hc := zeroCol (n / 2)
  by_cases he : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    simpa only [if_pos he, ← hn] using hc.2.2.1
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg he]
    calc
      A 0 n = A 0 (2 * (n / 2) + 1) := congrArg (A 0) hn
      _ = 2 * (↑(n / 2) : ℤ) + 1 := hc.2.2.2
      _ = (n : ℤ) := by exact_mod_cast hn.symm

private theorem doublingZero (n : ℕ) : T 0 (2 * n) = A 0 n * T 0 n := by
  rw [(zeroCol n).1, zeroA]
  have hc := zeroCol (n / 2)
  by_cases he : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    rw [if_pos he, show T 0 n = (↑(n / 2) : ℤ) by simpa only [← hn] using hc.1]
    exact_mod_cast hn
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg he, show T 0 n = 1 by simpa only [← hn] using hc.2.1, mul_one]

private theorem primeChainZero :
    ∃ Q : ℕ → ℕ → ℤ, (∀ n, Q 0 n = A 0 n) ∧
      ∀ k n, Q k (Nat.nth Nat.Prime (k + 1) * n) = Q k n * Q (k + 1) n := by
  let Q : ℕ → ℕ → ℤ
    | 0, n => A 0 n
    | 1, n => if n % 2 = 0 then 1 else 3
    | _ + 2, _ => 1
  refine ⟨Q, fun _ => rfl, ?_⟩
  intro k n
  rcases k with _ | _ | k
  · change A 0 (Nat.nth Nat.Prime 1 * n) =
      A 0 n * (if n % 2 = 0 then 1 else 3)
    rw [Nat.nth_prime_one_eq_three, zeroA (3 * n), zeroA n,
      show (3 * n) % 2 = n % 2 by omega]
    push_cast
    split_ifs <;> ring
  · simp [Q, Nat.nth_prime_two_eq_five, show (5 * n) % 2 = n % 2 by omega]
  · rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := by
  constructor
  · intro n j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact doublingZero n
    · exact doublingPositive hj n
  · have h (j : ℕ) : ∃ Q : ℕ → ℕ → ℤ, (∀ n, Q 0 n = A j n) ∧
        ∀ k n, Q k (Nat.nth Nat.Prime (k + 1) * n) = Q k n * Q (k + 1) n := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact primeChainZero
      · exact primeChainPositive hj
    choose Q hQ using h
    exact ⟨fun k n j => Q j k n, fun n j => (hQ j).1 n, fun k n j => (hQ j).2 k n⟩
