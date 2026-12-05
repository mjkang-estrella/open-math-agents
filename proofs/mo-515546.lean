import OMAStatements.S_mo_515546

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  obtain ⟨hk₂, hkn⟩ := Finset.mem_Icc.mp hk
  have hfact := Nat.factorial_pos n
  have hprim := primorial_pos n
  refine ⟨Nat.not_prime_of_dvd_of_lt (dvd_add (Nat.dvd_factorial (by omega) hkn) (dvd_refl _))
    hk₂ (by omega), ?_⟩
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hle := Nat.le_of_dvd (show 0 < k by omega) hpk
  exact Nat.not_prime_of_dvd_of_lt
    (dvd_add (hp.dvd_primorial_iff.mpr (hle.trans hkn)) hpk) hp.two_le (by omega)
