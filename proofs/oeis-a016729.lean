import OMAStatements.S_oeis_a016729

open PowerSeries OMA.S_oeis_a016729

namespace OMA.X_oeis_a016729

theorem rec_a (m : ℕ) : a (m + 8) = a (m + 7) + a (m + 2) - a (m + 1) := by
  rw [a]

end OMA.X_oeis_a016729

open OMA.X_oeis_a016729 in
theorem OMA.solution : type_of% @OMA.S_oeis_a016729.main := by
  set c := PowerSeries.mk a with hc
  rw [show PowerSeries.mk a * (X ^ 7 - X ^ 6 - X + 1) = c - (c * X ^ 1) - (c * X ^ 6) + (c * X ^ 7) from by (try simp only [map_ofNat]); ring]
  rw [show (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) = X ^ 1 + X ^ 2 + X ^ 5 + X ^ 6 - C 2 * X ^ 7 from by (try simp only [map_ofNat]); ring]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_C_mul, hc, coeff_mk,
    coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show m + 8 - 1 = m + 7 from by omega, show m + 8 - 6 = m + 2 from by omega, show m + 8 - 7 = m + 1 from by omega]
    rw [rec_a m]
    ring
