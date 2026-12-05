import OMAStatements.S_arxiv_2407_21318

open OMA.S_arxiv_2407_21318 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_21318.main := by
  intro u hu k l
  have geom (q : ℂ) (m n : ℕ) : (∑ i ∈ Finset.range (m*n), q^i) =
      (∑ i ∈ Finset.range m, q^i) * ∑ j ∈ Finset.range n, (q^m)^j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      simp_rw [pow_add, ← Finset.mul_sum, ← pow_mul]
      ring
  unfold quantumInteger
  rw [geom]
  have hp : (u^2)^k = (u^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have he : u ^ (1-(k*l : ℕ) : ℤ) = u^(1-(k:ℤ)) * (u^k)^(1-(l:ℤ)) := by
    rw [← zpow_natCast u k, ← zpow_mul, ← zpow_add₀ hu]
    congr 1
    push_cast
    ring
  rw [hp, he]
  ring
