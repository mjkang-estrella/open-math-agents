import OMAStatements.S_mo_359679

open OMA.S_mo_359679

theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  intro p hp hinj
  have : Fact p.Prime := ⟨hp⟩
  have hp₁ : 1 < p := hp.one_lt
  let d := p - 1
  let a := d • rootExponent p 0
  let b := d • rootExponent p 1
  have hA : (a : ℚ≥0) = (d : ℚ≥0) := by
    change (d : ℚ≥0) * (1 / (p : ℚ≥0) ^ 0) = _
    simp
  have hB : (b : ℚ≥0) = (d : ℚ≥0) / p := by
    change (d : ℚ≥0) * (1 / (p : ℚ≥0) ^ 1) = _
    rw [pow_one, mul_one_div]
  have hpc : (p : ℚ≥0) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hba : (b : ℚ≥0) < a := by
    rw [hA, hB]
    apply div_lt_self
    · exact_mod_cast (show 0 < d by dsimp [d]; omega)
    · exact_mod_cast hp₁
  have hpba : p • b = a := by
    apply Subtype.ext
    change (p : ℚ≥0) * (b : ℚ≥0) = a
    rw [hB, hA, mul_comm, div_mul_cancel₀ _ hpc]
  have hmono (n : ℕ) : rootMonomial p n ^ d =
      AddMonoidAlgebra.single (d • rootExponent p n) 1 := by
    simp [rootMonomial]
  let I := quotientIdeal p
  let m : RootPolynomialRing p := AddMonoidAlgebra.single b 1
  have hgen : rootMonomial p 0 ^ (p - 1) = AddMonoidAlgebra.single a 1 := hmono 0
  have hm : m ∉ I := by
    intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 h
    rw [hgen] at hr
    have he (t : exponents p) : a + t ≠ b := by
      intro h
      have h' := congrArg Subtype.val h
      change (a : ℚ≥0) + (t : ℚ≥0) = b at h'
      have := le_add_of_nonneg_right (show (0 : ℚ≥0) ≤ t from zero_le) (a := (a : ℚ≥0))
      exact (not_le_of_gt hba) (h' ▸ this)
    have hz := AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
      (1 : ZMod p) r he
    rw [← hr] at hz
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [m] using hz)
  have hm₀ : Ideal.Quotient.mk I m ≠ 0 :=
    fun h => hm (Ideal.Quotient.eq_zero_iff_mem.1 h)
  apply hm₀
  apply hinj
  change (Ideal.Quotient.mk I m) ^ p = 0 ^ p
  rw [zero_pow hp.ne_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have hmp : m ^ p = rootMonomial p 0 ^ (p - 1) := by simp [m, hpba, hgen]
  rw [hmp]
  exact Ideal.mem_span_singleton_self _
