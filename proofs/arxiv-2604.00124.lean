import OMAStatements.S_arxiv_2604_00124

open OMA.S_arxiv_2604_00124 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · intro L R K _ _ _ P weight f g z
    simp only [multiplyBySum, shuffle, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h := Equiv.sum_comp σ z
    rw [Fintype.sum_sum_type] at h
    rw [← h]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hp hne
    have hmul : translate p (f * ∑ i, MvPolynomial.X i) =
        translate p f * translate p (∑ i, MvPolynomial.X i) := map_mul _ _ _
    have hf0 : translate p f ≠ 0 := by
      intro h
      apply hne
      rw [hmul, h, zero_mul]
    have h1 := hf k p hk hp hf0
    have hdeg : (translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree ≤ 1 := by
      rw [map_sum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      simp only [OMA.S_arxiv_2604_00124.translate, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · exact (MvPolynomial.totalDegree_X _).le
    have h2 := MvPolynomial.totalDegree_mul (translate p f) (translate p (∑ i, MvPolynomial.X i))
    rw [hmul]
    have h3 : ((translate p f * translate p (∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
        (translate p f).totalDegree + 1 := by
      exact_mod_cast h2.trans (by omega)
    linarith
