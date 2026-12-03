import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C hz ha hc p
  refine ⟨?_, fun hp => ⟨p, hp, 0, hz p⟩⟩
  rintro ⟨c, hmem, t, ht⟩
  have hpc : p = c := calc
    p = F (-t + t) p := by simp [hz]
    _ = F (-t) (F t p) := ha _ _ _
    _ = c := by rw [ht, hc _ hmem]
  rwa [hpc]
