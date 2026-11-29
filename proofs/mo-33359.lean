import OMAStatements.S_mo_33359

theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  intro n K h
  unfold OMA.S_mo_33359.alternatingInverse
  have hg := geom_sum_mul (1 - K) n
  rw [h] at hg
  have e : (∑ j ∈ Finset.range n, (1 - K) ^ j) * K =
      -((∑ j ∈ Finset.range n, (1 - K) ^ j) * ((1 - K) - 1)) := by
    rw [show (1 - K) - 1 = -K by abel, mul_neg, neg_neg]
  rw [e, hg]
  simp
