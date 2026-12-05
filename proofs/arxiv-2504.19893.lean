import OMAStatements.S_arxiv_2504_19893

open MvPolynomial OMA.S_arxiv_2504_19893

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893.main := by
  intro K _ ℓ G T C _ hC i j hij
  obtain ⟨c, hc, hreach⟩ := hC
  have hdisj (a : Fin ℓ) (ha : a ∈ C) : a ∉ T := by
    obtain ⟨p⟩ := (hreach a).mp ha
    generalize hp : p.reverse = q
    cases q with
    | nil => exact hc
    | cons hadj _ => exact hadj.2.1
  have hnested (a b : Fin ℓ) (hab : G.Adj a b) (ha : a ∈ C) (hb : b ∉ C) : b ∈ T := by
    by_contra h
    exact hb ((hreach b).mpr (((hreach a).mp ha).trans
      ((show (removeVerts G T).Adj a b from ⟨hab, hdisj a ha, h⟩).reachable)))
  simp only [map_sub, sepDer, MvPolynomial.mkDerivation_X]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp only [hi, hj, if_true, if_false]
  · have hprod (s : Finset (Fin ℓ)) :
        (X i - X j : MvPolynomial (Fin ℓ) K) ∣
          ((∏ t ∈ s, (X i - X t)) - ∏ t ∈ s, (X j - X t)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        rw [show
          (X i - X a : MvPolynomial (Fin ℓ) K) * (∏ t ∈ s, (X i - X t)) -
              (X j - X a) * (∏ t ∈ s, (X j - X t)) =
            (X i - X j) * (∏ t ∈ s, (X i - X t)) +
            (X j - X a) * ((∏ t ∈ s, (X i - X t)) - ∏ t ∈ s, (X j - X t)) by ring]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
    exact hprod T
  · rw [sub_zero]
    exact Finset.dvd_prod_of_mem (fun t => X i - X t) (hnested i j hij hi hj)
  · rw [zero_sub]
    have hd := Finset.dvd_prod_of_mem (fun t => (X j - X t : MvPolynomial (Fin ℓ) K))
      (hnested j i hij.symm hj hi)
    simpa [neg_sub] using hd.neg_right.neg_left
  · simp
