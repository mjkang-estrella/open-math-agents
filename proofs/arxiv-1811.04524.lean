import OMAStatements.S_arxiv_1811_04524

open OMA.S_arxiv_1811_04524

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have havg (v : V) : φ (average ρ H v) = φ v := by
    have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [average, map_smul, smul_eq_mul, map_sum, hφ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hdual (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K] (v : V)
      (hv : ∀ g : K, ρ g.1 v = v) : dualAverage ρ K φ v = φ v := by
    have hn : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [dualAverage, show ∀ g : K, ρ g.1⁻¹ v = v from fun g => hv g⁻¹,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  constructor
  · intro _ v hv
    rw [hdual Hup v hv, map_smul, smul_eq_mul, havg]
    have hd : (da : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero da
    field_simp
  · intro _ v hv
    rw [hdual Hdown v hv, map_smul, smul_eq_mul, havg]
    have hd : (db : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero db
    field_simp
