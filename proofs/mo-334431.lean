import OMAStatements.S_mo_334431

open Polynomial OMA.S_mo_334431 in
theorem OMA.solution : type_of% @OMA.S_mo_334431.main := by
  constructor
  · intro R _ a d n
    unfold consecutive
    rw [two_mul,Finset.prod_range_add,prod_comp]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [sub_comp, add_comp, X_comp, C_comp, Nat.cast_add, add_mul, map_add]
    ring
  · intro R _ p c n hp hfac k hk
    change (k.factorial : R) * (taylor c p).coeff k = _
    have hdeg : (hasseDeriv k p).natDegree < n-k+1 := by
      have := natDegree_hasseDeriv_le p k
      omega
    rw [taylor_coeff, eval_eq_sum_range' hdeg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hn : l ≤ n := by have := Finset.mem_range.mp hl; omega
    have hchoose : (((l+k).choose k : ℕ) : R) * l.factorial * k.factorial = (l+k).factorial := by
      simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t:R)) (Nat.add_choose_mul_factorial_mul_factorial l k)
    rw [hasseDeriv_coeff, Nat.add_comm k l, eq_div_iff (hfac l hn), ← hchoose]
    ring
