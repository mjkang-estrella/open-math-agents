import OMAStatements.S_mo_392481

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp hp2
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hk' : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  have hp₃ : 3 ≤ (p : ℤ) := by
    have := hp.two_le
    omega
  refine ⟨?_, ?_⟩
  · have hd : 2 * (((p : ℤ) - 1) / 2) + 1 = (p : ℤ) := by omega
    refine ⟨_, by rw [hd]; omega, by rw [hd], ?_⟩
    rw [abs_of_nonneg (by omega), max_eq_right (by omega)]
  · rintro m ⟨x, hx, hd, rfl⟩
    have h := Int.natAbs_le_of_dvd_ne_zero hd hx
    have h₀ : (p : ℤ) ≤ |2 * x + 1| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    have h₁ : |2 * x + 1| ≤ 2 * |x| + 1 := by
      simpa [abs_mul] using abs_add_le (2 * x) (1 : ℤ)
    exact (by omega : ((p : ℤ) - 1) / 2 ≤ |x|).trans (le_max_right _ _)
