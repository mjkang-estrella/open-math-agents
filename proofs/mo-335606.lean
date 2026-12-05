import OMAStatements.S_mo_335606

open OMA.S_mo_335606 Set in
theorem OMA.solution : type_of% @OMA.S_mo_335606.main := by
  classical
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  have hcard : Nat.card (Vertex n) = 2 * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]
  have side (b : ZMod 2) : (range (fun t : ZMod n => (b, t))).ncard = n := by
    rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    exact fun _ _ h => congrArg Prod.snd h
  constructor
  · intro S ⟨x, hx⟩ hs
    by_cases hall : ∀ y ∈ S, y.1 = x.1
    · let b := x.1 + 1
      have hneq : x.1 ≠ b := by
        intro h
        have he : x.1 + 0 = x.1 + 1 := by simpa [b] using h
        exact zero_ne_one (add_left_cancel he)
      refine hs.trans (le_of_eq (side b).symm |>.trans (ncard_le_ncard ?_))
      rintro y ⟨t, rfl⟩
      exact ⟨fun h => hneq (hall _ h).symm, x, hx, hneq⟩
    · push Not at hall
      obtain ⟨z, hz, hzx⟩ := hall
      have heq : boundary S = Sᶜ := by
        ext y
        constructor
        · exact And.left
        · intro hy
          refine ⟨hy, ?_⟩
          by_cases hh : y.1 = x.1
          · refine ⟨z, hz, ?_⟩
            change z.1 ≠ y.1
            rwa [hh]
          · exact ⟨x, hx, Ne.symm hh⟩
      rw [heq, ncard_compl, hcard]
      omega
  · intro x y z hxy hyz _
    let bad : Finset (ZMod n) := {y.2, (z - y + x).2}
    have hc : bad.card ≤ 2 := by
      dsimp [bad]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have hnot := (Finset.card_lt_iff_ne_univ bad).1 (by rw [ZMod.card]; omega)
    have hex : ∃ t, t ∉ bad := by
      by_contra! h
      exact hnot (Finset.eq_univ_of_forall h)
    obtain ⟨t, ht⟩ := hex
    let w : Vertex n := (y.1, t)
    have hwy : w ≠ y := by
      intro he
      have het : t = y.2 := congrArg Prod.snd he
      exact ht (by simp [bad, het])
    have hdiff : w - x ≠ z - y := by
      intro he
      have he' : w = z - y + x := (sub_eq_iff_eq_add.mp he)
      have ht' : t = (z - y + x).2 := congrArg Prod.snd he'
      exact ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ht')))
    exact ⟨w, hwy, hxy, hyz, by abel, fun e => hwy (sub_left_inj.mp e), hdiff⟩
