import OMAStatements.S_mo_194847

open OMA.S_mo_194847

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  classical
  intro K E ι _ _ _ _ c A v ⟨hv, hc, ht⟩ hp i j hij z hz
  let b := inner K (v i) (v j)
  have hb : ‖b‖ = c := hc i j hij
  have hb0 : b ≠ 0 := by intro h; exact hp.ne' (by simpa [h] using hb.symm)
  let u : ι → K := fun k => if k = j then z / b else 1
  have hu : ∀ k, ‖u k‖ = 1 := by
    intro k
    by_cases hk : k = j
    · simp [u, hk, norm_div, hz, hb, hp.ne']
    · simp [u, hk]
  have hphase (k l : ι) : ‖inner K (u k • v k) (u l • v l)‖ = ‖inner K (v k) (v l)‖ := by
    simp [inner_smul_left, inner_smul_right, norm_mul, hu]
  refine ⟨u,hu,?_,⟨?_,?_,?_⟩,?_⟩
  · intro k hk
    simp [u,hk]
  · intro k
    simp [norm_smul,hu,hv]
  · intro k l hkl
    rw [hphase, hc k l hkl]
  · intro x
    simp [inner_smul_left, norm_mul, hu, ht]
  · change inner K (u i • v i) (u j • v j) = z
    simp [inner_smul_left, inner_smul_right, u, hij, ← show b = inner K (v i) (v j) from rfl, hb0]
