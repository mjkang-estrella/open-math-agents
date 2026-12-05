import OMAStatements.S_mo_504267

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  constructor
  · apply Set.Infinite.mono _ (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num))
    rintro p ⟨hp, hmod⟩
    refine ⟨hp, fun hirr => ?_⟩
    haveI := Fact.mk hp
    have hp4 : p % 4 = 1 := hmod
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    obtain ⟨y, hy⟩ := hsq
    have hroot : IsRoot (X ^ 2 + 1 : (ZMod p)[X]) y := by
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      linear_combination -hy
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
    have h2 : (X ^ 2 + 1 : (ZMod p)[X]).degree = 2 := by compute_degree!
    rw [h1] at h2
    exact absurd h2 (by decide)
  · apply Set.Infinite.mono _
      (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by norm_num) (by norm_num))
    rintro p ⟨hp, hmod⟩
    refine ⟨hp, ?_⟩
    haveI := Fact.mk hp
    have hp4 : p % 4 = 3 := hmod
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by compute_degree!
      rw [this]
      decide
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
      have : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination (-1 : ZMod p) * hx⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp this) hp4
