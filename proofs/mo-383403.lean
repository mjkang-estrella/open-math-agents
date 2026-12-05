import OMAStatements.S_mo_383403

open OMA.S_mo_383403

theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  classical
  intro C _ empty s hs
  let f (n : ℕ) : ℂ := (cycleCoefficient C n : ℂ)*(n : ℂ)^(-s)
  have hmul {m n : ℕ} (h : Nat.Coprime m n) : f (m*n) = f m*f n := by
    by_cases hm : m = 0
    · simp [hm,f,cycleCoefficient]
    by_cases hn : n = 0
    · simp [hn,f,cycleCoefficient]
    have hco : cycleCoefficient C (m*n) = cycleCoefficient C m * cycleCoefficient C n := by
      simp only [cycleCoefficient,hm,hn,mul_ne_zero hm hn,if_false]
      rw [Nat.factorization_mul_of_coprime h,
        Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]
    simp only [f,hco,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    ring
  have h₁ : f 1 = 1 := by simp [f,cycleCoefficient]
  have h₀ : f 0 = 0 := by simp [f,cycleCoefficient]
  have hp (p : Nat.Primes) (k : ℕ) :
      f ((p : ℕ)^k) = (Nat.card (C p k) : ℂ)*(p : ℕ)^ (-(k : ℂ)*s) := by
    have hp0 : (p : ℕ) ≠ 0 := p.property.ne_zero
    have hco : cycleCoefficient C ((p : ℕ)^k) = Nat.card (C p k) := by
      simp only [cycleCoefficient,pow_ne_zero k hp0,if_false,p.property.factorization_pow]
      exact Finsupp.prod_single_index (empty p)
    simp only [f,hco,Nat.cast_pow,← Complex.natCast_cpow_natCast_mul]
    rw [mul_neg,neg_mul]
  simp_rw [← hp]
  exact EulerProduct.eulerProduct_tprod h₁ hmul hs h₀
