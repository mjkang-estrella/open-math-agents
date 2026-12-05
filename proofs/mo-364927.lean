import OMAStatements.S_mo_364927

open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  let I : Ideal (𝓞 K) := Ideal.span {a}
  have haI : a ∈ I := Ideal.subset_span (Set.mem_singleton a)
  have hnorm : I.absNorm = (Algebra.norm ℤ a).natAbs := Ideal.absNorm_span_singleton a
  have hzero : I = ⊥ → a = 0 := fun h => Ideal.mem_bot.mp (h ▸ haI)
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr ⟨I, h, fun hI => ha (hzero hI), haI, hnorm.symm⟩
  · rintro (rfl | ⟨P, hP, hP0, haP, hN⟩)
    · simpa using (Ideal.isPrime_bot : (⊥ : Ideal (𝓞 K)).IsPrime)
    · have hIP : I ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr haP
      have he : I.absNorm = P.absNorm := hnorm.trans hN
      have hI0 : I ≠ ⊥ := by
        intro hI
        exact hP0 ((Ideal.absNorm_eq_zero_iff).mp (he ▸ (Ideal.absNorm_eq_zero_iff).mpr hI))
      have hfin : I.toAddSubgroup.FiniteIndex :=
        AddSubgroup.finiteIndex_iff.mpr (fun h => hI0 (Ideal.absNorm_eq_zero_iff.mp h))
      have hi : I = P := by
        by_contra hne
        have hlt : I.toAddSubgroup < P.toAddSubgroup := by
          refine lt_of_le_of_ne hIP fun hh => hne ?_
          ext x
          exact Iff.of_eq (congrArg (fun H : AddSubgroup (𝓞 K) => x ∈ H) hh)
        have hidx := AddSubgroup.index_strictAnti hlt
        exact hidx.ne he.symm
      change I.IsPrime
      rwa [hi]
