import OMAStatements.S_mo_222508

open OMA.S_mo_222508 in
theorem OMA.solution : type_of% @OMA.S_mo_222508.main := by
  intro n l μ _ _ P m v t hv hmax ht
  letI : PartialOrder (Tab n l μ) := P
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let S : Finset (Fin m) := Finset.univ.filter (fun i => g i ≠ 0)
  have hS : (S.image t).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨t i, Finset.mem_image_of_mem t (by simp [S, hi])⟩
  obtain ⟨s, hsmem, hsmax⟩ := @Finset.exists_maximal _ P.toLE _ _ hS
  obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hsmem
  have hgi : g i ≠ 0 := (Finset.mem_filter.1 hiS).2
  have hev := congrFun hg (t i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · exact mul_ne_zero hgi (hv i) hev
  · intro j _ hji
    by_cases hgj : g j = 0
    · simp [hgj]
    · by_cases hvj : v j (t i) = 0
      · simp [hvj]
      · exfalso
        have hle := hmax j (t i) hvj
        have hjS : t j ∈ S.image t := Finset.mem_image_of_mem t (by simp [S, hgj])
        exact hji (ht (le_antisymm (hsmax hjS hle) hle))
  · intro h
    exact absurd (Finset.mem_univ i) h
