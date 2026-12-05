import OMAStatements.S_mo_38221

open Finset OMA.S_mo_38221

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have hball (q : ℕ) (x : Finset (Fin n)) : x ∈ ball n q ↔ x.card ≤ q := by simp [ball]
  have hboundary : boundary n (ball n p) r = ball n (p + r) \ ball n p := by
    ext x
    simp only [boundary, mem_filter, mem_univ, true_and, mem_sdiff, hball]
    constructor
    · rintro ⟨hout, y, hy, hxy⟩
      have hlt : p < x.card := by
        by_contra! h
        have hpos := hout x h
        simpa [OMA.S_mo_38221.dist] using hpos
      have hd : (x \ y).card ≤ (symmDiff x y).card := by
        apply card_le_card
        intro i hi
        exact mem_union_left _ hi
      have hi : (x ∩ y).card ≤ y.card := card_le_card inter_subset_right
      have hc := card_sdiff_add_card_inter x y
      unfold OMA.S_mo_38221.dist at hxy
      have hp : y.card ≤ p := hy
      exact ⟨by omega, by omega⟩
    · rintro ⟨hxr, hp⟩
      have hlt : p < x.card := by omega
      obtain ⟨y, hyx, hyp⟩ := exists_subset_card_eq hlt.le
      refine ⟨?_, y, hyp.le, ?_⟩
      · intro z hz
        by_contra! he
        have hz' : z.card ≤ p := hz
        have hs : symmDiff x z = ∅ := card_eq_zero.mp (by unfold OMA.S_mo_38221.dist at he; omega)
        have hEq : x = z := symmDiff_eq_bot.mp hs
        exact (not_le_of_gt hlt) (hEq.symm ▸ hz')
      · unfold OMA.S_mo_38221.dist
        rw [symmDiff, sdiff_eq_empty_iff_subset.mpr hyx]
        change ((x \ y ⊔ ⊥) : Finset (Fin n)).card ≤ r
        rw [sup_bot_eq, card_sdiff_of_subset hyx, hyp]
        omega
  refine ⟨hboundary, ?_⟩
  rw [hboundary]
  let t := Ioc p (p + r)
  have hdecomp : ball n (p + r) \ ball n p =
      t.biUnion (fun k => (univ : Finset (Fin n)).powersetCard k) := by
    ext x
    simp only [mem_sdiff, hball, mem_biUnion, t, mem_Ioc, mem_powersetCard_univ]
    constructor
    · rintro ⟨hle, hnle⟩
      exact ⟨x.card, ⟨by omega, hle⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hk'⟩, rfl⟩
      exact ⟨hk', by omega⟩
  rw [hdecomp, card_biUnion]
  · simp [card_powersetCard, t]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hi hj
    exact hij ((mem_powersetCard_univ.mp hi).symm.trans (mem_powersetCard_univ.mp hj))
