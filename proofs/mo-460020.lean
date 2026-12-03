import OMAStatements.S_mo_460020

open Set OMA.S_mo_460020

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f
  letI := partialTarget Y
  change (Continuous (totalize D f) ↔ IsOpen D ∧ Continuous f) ∧ _
  classical
  have hsome (x : D) : totalize D f x = some (f x) := by simp [totalize,x.property]
  have hnone {x : X} (hx : x ∉ D) : totalize D f x = none := by simp [totalize,hx]
  have hopen (U : Set Y) (hU : IsOpen U) : IsOpen (Option.some '' U) :=
    ⟨by simpa [preimage_image_eq _ (Option.some_injective Y)] using hU, by simp⟩
  constructor
  · constructor
    · intro hc
      refine ⟨?_,?_⟩
      · have h := (hopen univ isOpen_univ).preimage hc
        convert h using 1
        ext x
        by_cases hx : x ∈ D
        · simp [hx, show totalize D f x = some (f ⟨x,hx⟩) from hsome ⟨x,hx⟩]
        · simp [hx,hnone hx]
      · rw [continuous_def]
        intro U hU
        have h := ((hopen U hU).preimage hc).preimage (continuous_subtype_val (p := fun x => x ∈ D))
        convert h using 1
        ext x
        simp [hsome x]
    · rintro ⟨hD,hf⟩
      rw [continuous_def]
      intro U hU
      by_cases hn : none ∈ U
      · rw [hU.2 hn,preimage_univ]
        exact isOpen_univ
      · have h := hD.isOpenMap_subtype_val (f ⁻¹' (Option.some ⁻¹' U)) (hU.1.preimage hf)
        convert h using 1
        ext x
        by_cases hx : x ∈ D
        · simp [show totalize D f x = some (f ⟨x,hx⟩) from hsome ⟨x,hx⟩]
          aesop
        · simp [hnone hx,hn,hx]
  · intro K _ U hU
    constructor
    · intro h
      by_cases hn : none ∈ U
      · exact Or.inl (hU.2 hn)
      · right
        intro x hx
        have hxu := h (mem_image_of_mem _ hx)
        by_cases hxd : x ∈ D
        · refine ⟨hxd,?_⟩
          change some (f ⟨x,hxd⟩) ∈ U
          exact hsome ⟨x,hxd⟩ ▸ hxu
        · exact (hn (hnone hxd ▸ hxu)).elim
    · rintro (rfl|h)
      · exact subset_univ _
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨hxd,hu⟩ := h x hx
        change some (f ⟨x,hxd⟩) ∈ U at hu
        exact (hsome ⟨x,hxd⟩).symm ▸ hu
