import OMAStatements.S_mo_476199

namespace OMA.X_mo_476199

theorem sq_mod : ∀ a < 24, Nat.Coprime a 24 → a ^ 2 % 24 = 1 := by decide

theorem pow_mod24 (p x : ℕ) (hp : Nat.Coprime p 24) (hx : Odd x) : p ^ x % 24 = p % 24 := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : (p % 24) ^ 2 % 24 = 1 :=
    sq_mod (p % 24) (Nat.mod_lt _ (by norm_num)) (by show Nat.gcd (p % 24) 24 = 1; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hp)
  have h2 : p ^ 2 % 24 = 1 := by rw [Nat.pow_mod]; exact h1
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow]
  simp

end OMA.X_mo_476199

theorem OMA.solution : type_of% @OMA.S_mo_476199.main := by
  intro p q r x y z _ _ _ hp hq hr _ _ _ hx hy hz h1 h2
  have a := OMA.X_mo_476199.pow_mod24 p x hp hx
  have b := OMA.X_mo_476199.pow_mod24 q y hq hy
  have c := OMA.X_mo_476199.pow_mod24 r z hr hz
  omega
