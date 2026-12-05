import OMAStatements.S_mo_36260

theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  intro p n m _ Q
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Finset.sum_comm]
  simp_rw [fun x => AddChar.sum_mulShift (Q x) (ZMod.isPrimitive_stdAddChar p),
    ZMod.card]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  exact (mul_div_cancel_right₀ _ hp).symm
