import OMAStatements.S_mo_245434

namespace OMA.X_mo_245434

theorem idem {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] [PerfectRing R p]
    (P : Ideal R) (hP : P.IsPrime) (J : Ideal R) (hPJ : P ≤ J) : P ≤ J * P := by
  intro x hx
  obtain ⟨y, hy⟩ := surjective_frobenius R p x
  rw [frobenius_def] at hy
  have hyP : y ∈ P := hP.mem_of_pow_mem p (by rw [hy]; exact hx)
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [← hy, hq, pow_succ]
  exact Ideal.mul_mem_mul (hPJ (Ideal.pow_mem_of_mem P hyP _ (by omega))) hyP

end OMA.X_mo_245434

theorem OMA.solution : type_of% @OMA.S_mo_245434.main := by
  refine ⟨fun R _ _ I hI h => ?_, fun R _ p _ _ _ P hP => ?_, fun R _ _ p _ _ _ P hP => ?_⟩
  · apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) I hI
    · rw [Ideal.smul_eq_mul]; exact h.le
    · exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  · exact le_antisymm Ideal.mul_le_right (OMA.X_mo_245434.idem p P hP P le_rfl)
  · exact le_antisymm Ideal.mul_le_right
      (OMA.X_mo_245434.idem p P hP _ (IsLocalRing.le_maximalIdeal hP.ne_top))
