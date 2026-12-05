import OMAStatements.S_arxiv_2507_13154

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have hodd (h : Odd (Fintype.card A)) : Function.Bijective (fun x : A => x + x) := by
    have hc : (Nat.card A).Coprime 2 := Nat.coprime_two_right.mpr (by simpa [Nat.card_eq_fintype_card] using h)
    simpa only [two_nsmul] using (Nat.Coprime.nsmul_right_bijective (G := A) hc)
  refine ⟨⟨?_, hodd⟩, ?_⟩
  · intro hb
    by_contra h
    have h₂ : 2 ∣ Fintype.card A := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card (G := A) 2 h₂
    have haa : a + a = 0 := by
      rw [← two_nsmul, ← ha, addOrderOf_nsmul_eq_zero]
    have ha₀ := hb.injective (show a + a = 0 + 0 by simpa using haa)
    simp [ha₀] at ha
  · intro ho
    have hb := hodd ho
    have hm : Measurable (fun x : A => x + x) := Measurable.of_discrete
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, Measure.count_apply (hs.preimage hm), Measure.count_apply hs]
    rw [← hb.injective.encard_image, hb.surjective.image_preimage]
