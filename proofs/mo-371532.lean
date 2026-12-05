import OMAStatements.S_mo_371532

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  have hepi : Epi (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
    have : Int.castRingHom ℚ = algebraMap ℤ ℚ := rfl
    rw [this, CommRingCat.epi_iff_epi]
    infer_instance
  refine ⟨ConcreteCategory.mono_of_injective _ Int.cast_injective, ?_⟩
  rintro ⟨h⟩
  have hiso := isIso_of_regularMono_of_epi _ h
  have hb := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (Int.castRingHom ℚ))
  obtain ⟨n, hn⟩ := hb.2 (1 / 2 : ℚ)
  have hn' : ((n : ℤ) : ℚ) = 1 / 2 := hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
  have h3 : (2 : ℤ) * (n : ℤ) = 1 := by exact_mod_cast h2
  have h4 : (2 : ℤ) ∣ 1 := ⟨n, h3.symm⟩
  norm_num at h4
