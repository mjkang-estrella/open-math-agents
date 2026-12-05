import OMAStatements.S_mo_478472

open Polynomial OMA.S_mo_478472

theorem OMA.solution : type_of% @OMA.S_mo_478472.main := by
  intro g n hn
  have h₀ := Nat.mod_add_div n 65536
  have h₁ := Nat.mod_add_div (n / 65536) 65536
  have h₂ := Nat.mod_add_div (n / 65536 ^ 2) 65536
  have h₃ := Nat.mod_add_div (n / 65536 ^ 3) 65536
  rw [Nat.div_div_eq_div_mul] at h₁ h₂ h₃
  have h₄ : n / (65536 ^ 3 * 65536) = 0 :=
    Nat.div_eq_of_lt (by convert hn using 1 <;> norm_num)
  rw [h₄, mul_zero, add_zero] at h₃
  have total : (65536 ^ 0 * (digit n 0).val + 65536 ^ 1 * (digit n 1).val) +
      (65536 ^ 2 * (digit n 2).val + 65536 ^ 3 * (digit n 3).val) = n := by
    simp only [digit]
    norm_num at h₀ h₁ h₂ h₃ ⊢
    omega
  unfold query table
  simp only [← Polynomial.mul_modByMonic]
  rw [← pow_add, ← pow_add, ← pow_add]
  exact congrArg (fun m : ℕ => X ^ m %ₘ g) total
