import OMAStatements.S_mo_266109

theorem OMA.solution : type_of% @OMA.S_mo_266109.main := by
  intro p hp I G _ _ _ P _ _ hP hquot hcop f
  have hk : P ≤ f.rangeRestrict.ker := by
    intro x hx
    obtain ⟨k,hk⟩ := hP (⟨x,hx⟩ : P)
    have hx' : x ^ (p ^ k) = 1 := congrArg Subtype.val hk
    have hd : orderOf (f x) ∣ p ^ k := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx', map_one])
    apply Subtype.ext
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_left k) hd (orderOf_dvd_card))
  letI : IsCyclic (I ⧸ P) := hquot
  exact isCyclic_of_surjective (QuotientGroup.lift P f.rangeRestrict hk)
    (QuotientGroup.lift_surjective_of_surjective P f.rangeRestrict f.rangeRestrict_surjective hk)
