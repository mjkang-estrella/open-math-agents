import OMAStatements.S_mo_44410

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_44410.main := by
  have part1 : ∀ (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F), n < s.card →
      (∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) → ∀ m, c m = 0 := by
    intro F _ n c s hs hz m
    set P : F[X] := ∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ) with hPdef
    have hdeg : P.natDegree ≤ n := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hP : P = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := (Subtype.val : s → F))
        Subtype.val_injective (fun i => ?_) ?_
      · simp only [hPdef, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
        exact hz i i.2
      · simp only [Fintype.card_coe]; omega
    have := congrArg (fun q => q.coeff m) hP
    simp only [hPdef, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    simpa [Fin.val_inj, mul_ite, eq_comm] using this
  refine ⟨part1, fun F _ hinf n c hz m => ?_⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F (n + 1)
  exact part1 F n c s (by omega) (fun x _ => hz x) m
