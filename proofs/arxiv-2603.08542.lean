import OMAStatements.S_arxiv_2603_08542

open Finset Set OMA.S_arxiv_2603_08542

private theorem compareCuts (π : ℤ → ℤ) (hπ : Function.Bijective π)
    (hL : ∀ a, (leftSet π a).Finite) (hR : ∀ a, (rightSet π a).Finite)
    (a b : ℤ) (hab : a ≤ b) :
    (L π a : ℤ) - R π a = (L π b : ℤ) - R π b := by
  classical
  let T : Set ℤ := Set.Ioc a b
  let U : Set ℤ := π ⁻¹' T
  have hT : T.Finite := Set.finite_Ioc _ _
  have hU : U.Finite := hT.preimage hπ.1.injOn
  have hTU : T.ncard = U.ncard := by
    rw [← Set.ncard_image_of_injective U hπ.1]
    · congr 1
      exact (Set.image_preimage_eq _ hπ.2).symm
  let S := (hL a).toFinset ∪ (hR a).toFinset ∪ (hL b).toFinset ∪ (hR b).toFinset ∪
    hT.toFinset ∪ hU.toFinset
  let J (c i : ℤ) : ℤ := if i ≤ c then 1 else 0
  have hcount (Z : Set ℤ) (hZ : Z.Finite) (hZS : hZ.toFinset ⊆ S) :
      (∑ i ∈ S, Z.indicator (fun _ => (1 : ℤ)) i) = Z.ncard := by
    simp only [Set.indicator_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hfilter : S.filter (· ∈ Z) = hZ.toFinset := by
      ext i
      simp only [mem_filter, Set.Finite.mem_toFinset]
      exact ⟨And.right, fun h => ⟨hZS (hZ.mem_toFinset.2 h), h⟩⟩
    rw [hfilter, Set.ncard_eq_toFinset_card Z hZ]
  have hs (c : ℤ) (hl : (hL c).toFinset ⊆ S) (hr : (hR c).toFinset ⊆ S) :
      (∑ i ∈ S, (J c i - J c (π i))) = (L π c : ℤ) - R π c := by
    calc
      _ = ∑ i ∈ S, ((leftSet π c).indicator (fun _ => (1 : ℤ)) i -
          (rightSet π c).indicator (fun _ => (1 : ℤ)) i) := by
        apply sum_congr rfl
        intro i _
        simp only [J, leftSet, rightSet, Set.indicator_apply, mem_ofPred_eq]
        by_cases hi : i ≤ c <;> by_cases hx : π i ≤ c <;>
          simp [hi, hx, not_lt_of_ge, lt_of_not_ge]
      _ = _ := by
        rw [sum_sub_distrib, hcount _ (hL c) hl, hcount _ (hR c) hr]
        rfl
  have hd (i : ℤ) : J b i - J a i = T.indicator (fun _ => (1 : ℤ)) i := by
    simp only [Set.indicator_apply]
    change (if i ≤ b then (1 : ℤ) else 0) - (if i ≤ a then 1 else 0) =
      if a < i ∧ i ≤ b then 1 else 0
    by_cases hi : i ≤ a
    · simp [hi, hi.trans hab, not_lt_of_ge hi]
    · simp [hi, lt_of_not_ge hi]
  have ha := hs a (by intro i hi; simp [S, hi])
    (by intro i hi; simp [S, hi])
  have hb := hs b (by intro i hi; simp [S, hi])
    (by intro i hi; simp [S, hi])
  have hz : ∑ i ∈ S, ((J b i - J b (π i)) - (J a i - J a (π i))) = 0 := by
    calc
      _ = ∑ i ∈ S, ((J b i - J a i) - (J b (π i) - J a (π i))) := by
        apply sum_congr rfl
        intros
        ring
      _ = _ := by
        simp only [hd, sum_sub_distrib]
        have h₁ := hcount T hT (by intro i hi; simp only [S, Finset.mem_union]; tauto)
        have h₂ := hcount U hU (by intro i hi; simp only [S, Finset.mem_union]; tauto)
        have hpre (i : ℤ) :
            T.indicator (fun _ => (1 : ℤ)) (π i) = U.indicator (fun _ => (1 : ℤ)) i := by
          simp only [Set.indicator_apply, U, Set.mem_preimage]
        simp only [hpre]
        rw [h₁, h₂, hTU, sub_self]
  rw [sum_sub_distrib, hb, ha] at hz
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := by
  intro π hπ hL hR a b
  obtain h | h := le_total a b
  · exact compareCuts π hπ hL hR a b h
  · exact (compareCuts π hπ hL hR b a h).symm
