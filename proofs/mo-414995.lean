import OMAStatements.S_mo_414995

open OMA.S_mo_414995 in
theorem OMA.solution : type_of% @OMA.S_mo_414995.main := by
  have p2 : ∀ α : ℂ, α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I := by
    intro α
    constructor
    · intro h
      obtain ⟨m, n, hmn⟩ := h 1 ⟨1, 0, by simp⟩
      exact ⟨m, n, by simpa using hmn⟩
    · rintro ⟨m, n, rfl⟩ z ⟨p, q, rfl⟩
      refine ⟨m * p - n * q, m * q + n * p, ?_⟩
      push_cast
      linear_combination ((n : ℂ) * q) * Complex.I_sq
  have p3 : ∀ α : ℂ, α ∈ EndSet L' ↔
      ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
    intro α
    constructor
    · intro h
      obtain ⟨m, n, hmn⟩ := h ((1 : ℂ) / 2) ⟨1, 0, by simp⟩
      have h1 := congrArg Complex.re hmn
      have h2 := congrArg Complex.im hmn
      simp at h1 h2
      refine ⟨m, n, ?_⟩
      apply Complex.ext <;> simp <;> linarith
    · rintro ⟨m, n, rfl⟩ z ⟨p, q, rfl⟩
      refine ⟨m * p - 4 * n * q, m * q + n * p, ?_⟩
      push_cast
      linear_combination (2 * (n : ℂ) * q) * Complex.I_sq
  refine ⟨?_, p2, p3, ?_⟩
  · rintro z ⟨m, n, rfl⟩
    exact ⟨2 * m, n, by push_cast; ring⟩
  · intro heq
    have hI : Complex.I ∈ EndSet L := (p2 _).mpr ⟨0, 1, by simp⟩
    rw [heq] at hI
    obtain ⟨m, n, h⟩ := (p3 _).mp hI
    have h2 := congrArg Complex.im h
    simp at h2
    have h3 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h4 : 2 * n = 1 := by exact_mod_cast h3
    omega
