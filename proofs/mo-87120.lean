import OMAStatements.S_mo_87120

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  intro p q hp hq hpq
  constructor
  · intro n
    let a : ℤ := (p ^ n : ℕ)
    let b : ℤ := (q ^ n : ℕ)
    have hcop : IsCoprime a b := (Nat.coprime_pow_primes n n hp.out hq.out hpq).isCoprime
    obtain ⟨r, s, hrs⟩ := hcop
    have ha (x : ZMod (p ^ n)) : a • x = 0 := by
      rw [zsmul_eq_mul]
      change (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) * x = 0
      rw [Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hb (y : ZMod (q ^ n)) : b • y = 0 := by
      rw [zsmul_eq_mul]
      change (((q ^ n : ℕ) : ℤ) : ZMod (q ^ n)) * y = 0
      rw [Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hzero (t : ZMod (p ^ n) ⊗[ℤ] ZMod (q ^ n)) : t = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | add t u ht hu => simp [ht, hu]
      | tmul x y =>
        have hax : a • (x ⊗ₜ[ℤ] y) = 0 := by rw [TensorProduct.smul_tmul', ha, TensorProduct.zero_tmul]
        have hby : b • (x ⊗ₜ[ℤ] y) = 0 := by rw [← TensorProduct.tmul_smul, hb, TensorProduct.tmul_zero]
        calc
          x ⊗ₜ[ℤ] y = (r * a + s * b) • (x ⊗ₜ[ℤ] y) := by rw [hrs, one_smul]
          _ = 0 := by rw [add_smul, mul_smul, hax, mul_smul, hby, smul_zero, smul_zero, zero_add]
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  · let f := TensorProduct.mk ℤ ℤ_[p] ℤ_[q] 1
    have hinj : Function.Injective f :=
      Module.Flat.tensorProduct_mk_injective (R := ℤ) (S := ℤ_[p]) (M := ℤ_[q])
    exact ⟨⟨f 0, f 1, fun h => zero_ne_one (hinj h)⟩⟩
