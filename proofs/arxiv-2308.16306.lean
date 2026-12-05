import OMAStatements.S_arxiv_2308_16306

open OMA.S_arxiv_2308_16306

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306.main := by
  intro ι _ B p m hB hpp hmm
  obtain ⟨hs, hd, ho⟩ := hB
  have hdiag : contracted B p m none none = B p p := by
    change B p p + B p m + B m p + B m m = B p p
    rw [hs m p, hmm]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j)
    · rfl
    · simp [contracted, hs p j, hs m j]
    · simp [contracted, hs p i, hs m i]
    · exact hs _ _
  · rintro (_ | i)
    · rw [hdiag]
      exact hd p
    · exact hd i
  · rintro (_ | i) (_ | j) hne
    · exact (hne rfl).elim
    · obtain ⟨a, ha⟩ := ho p j j.2.1.symm
      obtain ⟨b, hb⟩ := ho m j j.2.2.symm
      refine ⟨a + b, ?_⟩
      rw [hdiag]
      simp only [contracted, Nat.cast_add]
      rw [hmm] at hb
      linear_combination ha + hb
    · obtain ⟨a, ha⟩ := ho i p i.2.1
      obtain ⟨b, hb⟩ := ho i m i.2.2
      refine ⟨a + b, ?_⟩
      simp only [contracted, Nat.cast_add]
      linear_combination ha + hb
    · exact ho i j (fun h => hne (congrArg some (Subtype.ext h)))
