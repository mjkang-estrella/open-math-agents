import OMAStatements.S_mo_99379

open OMA.S_mo_99379 Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  classical
  have rf (z : ℂ) (n : ℕ) : risingFactorial z (n+1) = risingFactorial z n * (z+n) := by
    simp [risingFactorial, Fin.prod_univ_castSucc]
  have rf1 (n : ℕ) : risingFactorial 1 n = (n.factorial : ℂ) := by
    induction n with
    | zero => simp [risingFactorial]
    | succ n ih => rw [rf,ih,Nat.factorial_succ]; push_cast; ring
  have rfneg (n : ℕ) : risingFactorial (-1) (n+2) = 0 := by
    induction n with
    | zero =>
      change risingFactorial (-1) (1+1) = 0
      rw [rf]
      norm_num
    | succ n ih => rw [show n+1+2=n+2+1 by omega,rf,ih,zero_mul]
  have ga (n : ℕ) : gaussianCoeff 1 1 1 1 n = 1 := by
    have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    simp [gaussianCoeff,rf1,h]
  let g := gaussianCoeff (-1) 1 2 1
  have g0 : g 0 = 1 := by norm_num [g,gaussianCoeff,risingFactorial]
  have g1 : g 1 = -(1/2) := by norm_num [g,gaussianCoeff,risingFactorial]
  have gz (n : ℕ) : g (n+2) = 0 := by simp [g,gaussianCoeff,rfneg]
  have series (n : ℕ) : productExampleCoeff n = if n=0 then 1 else (2:ℂ)⁻¹ := by
    have rev := Finset.sum_range_reflect g (n+1)
    simp only [Nat.add_sub_cancel] at rev
    unfold productExampleCoeff
    simp_rw [ga,one_mul]
    change (∑ k ∈ Finset.range (n+1), g (n-k)) = _
    rw [rev]
    clear rev
    cases n with
    | zero => simp [g0]
    | succ n =>
      simp only [Nat.succ_ne_zero,if_false]
      induction n with
      | zero => norm_num [Finset.sum_range_succ,g0,g1]
      | succ n ih => rw [Finset.sum_range_succ,gz,add_zero,ih]
  refine ⟨series,?_⟩
  rintro ⟨p,q,a,b,w,hh⟩
  let top (n : ℕ) := (∏ i, risingFactorial (a i) n) * w^n
  let den (n : ℕ) := (∏ i, risingFactorial (b i) n) * (n.factorial:ℂ)
  let P : Polynomial ℂ := C w * ∏ i, (C (a i) + X)
  let Q : Polynomial ℂ := (X+1) * ∏ i, (C (b i) + X)
  have rat (n) : top n / den n = if n=0 then 1 else (2:ℂ)⁻¹ := (hh n).trans (series n)
  have nz (n) : den n ≠ 0 := by
    intro h
    have h' := rat n
    rw [h,div_zero] at h'
    split at h' <;> norm_num at h'
  have mul (n) := (div_eq_iff (nz n)).mp (rat n)
  have topS (n) : top (n+1) = top n * P.eval (n:ℂ) := by
    simp [top,P,rf,pow_succ,Finset.prod_mul_distrib,Polynomial.eval_prod] <;> ring
  have denS (n) : den (n+1) = den n * Q.eval (n:ℂ) := by
    simp [den,Q,Nat.factorial_succ,rf,Finset.prod_mul_distrib,Polynomial.eval_prod] <;> ring
  have ratio (n : ℕ) : (if n=0 then 1 else (2:ℂ)⁻¹)*P.eval (n:ℂ) = (2:ℂ)⁻¹*Q.eval (n:ℂ) := by
    have h := mul (n+1)
    rw [topS,denS,mul n] at h
    simp only [Nat.succ_ne_zero,if_false] at h
    apply mul_right_cancel₀ (nz n)
    linear_combination h
  have polys : P = Q := by
    apply P.eq_of_infinite_eval_eq
    have hj : Function.Injective (fun n : ℕ => ((n+1:ℕ):ℂ)) := by
      intro a b he
      exact Nat.succ.inj (Nat.cast_injective he)
    apply (Set.infinite_range_of_injective hj).mono
    rintro z ⟨n,rfl⟩
    have h := ratio (n+1)
    simp only [Nat.succ_ne_zero,if_false] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℂ)⁻¹ ≠ 0) h
  have h := ratio 0
  simp only [if_true,Nat.cast_zero,one_mul,polys] at h
  have hzero : Q.eval 0 = 0 := by linear_combination 2*h
  have hd := denS 0
  simp [hzero] at hd
  exact nz 1 hd
