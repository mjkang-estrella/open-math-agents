import OMAStatements.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun B hB => ?_, ZMod.natCast_self p, ?_⟩
  · rintro ⟨a, ha1, haB, ha⟩
    rw [ZMod.natCast_eq_zero_iff] at ha
    have := Nat.le_of_dvd (by omega) ha
    omega
  · intro h
    have h1 : ((1 : ℕ) : ZMod p) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
