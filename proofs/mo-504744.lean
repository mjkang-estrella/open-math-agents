import OMAStatements.S_mo_504744

theorem OMA.solution : type_of% @OMA.S_mo_504744.main := by
  intro x n y hx hn
  have hx2 : 2 ≤ x := by omega
  rw [← Nat.geomSum_eq hx2 n]
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h4 : 4 ∣ ∑ k ∈ Finset.range m, x ^ (k + 2) := by
    refine Finset.dvd_sum fun k _ => ?_
    obtain ⟨j, hj⟩ : 2 ∣ x := by omega
    exact ⟨j ^ 2 * x ^ k, by rw [pow_add, hj]; ring⟩
  have hs : ∑ k ∈ Finset.range (m + 2), x ^ k = ∑ k ∈ Finset.range m, x ^ (k + 2) + x + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> ring_nf <;> omega
  rw [hs] at h
  omega
