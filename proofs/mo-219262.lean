import OMAStatements.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_mul]
  rw [this, geom_sum_eq hd, ← pow_mul, mul_comm, pow_mul, hN, one_pow, sub_self, zero_div]
