import OMAStatements.S_arxiv_2608_11325

open OMA.S_arxiv_2608_11325 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hd n hlast
  have rankZ (k : ℕ) : Module.finrank K (Z C d k) + r C d k = Module.finrank K (C k) := by
    cases k with
    | zero =>
      change Module.finrank K (⊤ : Submodule K (C 0)) + 0 = _
      rw [add_zero, finrank_top]
    | succ k =>
      change Module.finrank K (LinearMap.ker (d k)) + Module.finrank K (LinearMap.range (d k)) = _
      rw [add_comm]
      exact LinearMap.finrank_range_add_finrank_ker (d k)
  have rle (k : ℕ) : LinearMap.range (d k) ≤ Z C d k := by
    cases k with
    | zero => exact le_top
    | succ k =>
      rintro x ⟨y, rfl⟩
      exact DFunLike.congr_fun (hd k) y
  have here (k : ℕ) : Module.finrank K (C k) =
      Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
    have he := (Submodule.comapSubtypeEquivOfLe (rle k)).finrank_eq
    have hs := ((LinearMap.range (d k)).comap (Z C d k).subtype).finrank_quotient_add_finrank
    change Module.finrank K (H C d k) +
      Module.finrank K ((LinearMap.range (d k)).comap (Z C d k).subtype) = _ at hs
    change _ = r C d (k + 1) at he
    rw [he] at hs
    have hZ := rankZ k
    omega
  have rlast : r C d (n + 1) = 0 := by
    haveI := hlast (n + 1) (by omega)
    have he : d n = 0 := by ext x; simp [Subsingleton.elim x 0]
    simp [r, he]
  have shift : (∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k) =
      X * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, rlast]
    simp only [r, Nat.cast_zero, pow_zero, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  have poly :
      (∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k) =
      (∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k) +
        (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
    simp_rw [here, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [shift]
    ring
  refine ⟨here, poly, ?_⟩
  have he := congrArg (Polynomial.evalRingHom (-1 : ℤ)) poly
  simp only [map_add, map_mul, map_sum, map_natCast, map_pow, map_one, Polynomial.coe_evalRingHom,
    eval_X, add_neg_cancel, zero_mul, add_zero] at he
  exact he
