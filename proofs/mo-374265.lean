import OMAStatements.S_mo_374265

open OMA.S_mo_374265 in
theorem OMA.solution : type_of% @OMA.S_mo_374265.main := by
  have hS : S = {z : ℂ | z.re = 0 ∧ |z.im| < 1} := by
    ext z
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, ?_⟩
      have : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by simp [sq]; ring
      rw [this, h0] at h1
      rw [← sq_lt_one_iff_abs_lt_one]
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨h0, ?_⟩
      have : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by simp [sq]; ring
      rw [this, h0]
      have := (sq_lt_one_iff_abs_lt_one z.im).mpr h1
      linarith
  set f : ℝ → ℂ := fun t => (t : ℂ) * Complex.I with hf
  have hfc : Continuous f := by fun_prop
  have hT : {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} = f '' Set.Icc (-1) 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, hf]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨z.im, abs_le.mp h1, ?_⟩
      apply Complex.ext <;> simp [h0]
    · rintro ⟨t, ht, rfl⟩
      simp [abs_le, ht.1, ht.2]
  have hTc : IsCompact {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    rw [hT]; exact isCompact_Icc.image hfc
  have hcl : closure S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ hTc.isClosed
      rw [hS]
      rintro z ⟨h0, h1⟩
      exact ⟨h0, h1.le⟩
    · rw [hT]
      have hsub : f '' Set.Ioo (-1) 1 ⊆ S := by
        rintro z ⟨t, ht, rfl⟩
        rw [hS]
        simp [hf, abs_lt, ht.1, ht.2]
      calc f '' Set.Icc (-1) 1 = f '' closure (Set.Ioo (-1) 1) := by
            rw [closure_Ioo (by norm_num)]
        _ ⊆ closure (f '' Set.Ioo (-1) 1) := image_closure_subset_closure_image hfc
        _ ⊆ closure S := closure_mono hsub
  refine ⟨isOpen_univ, ?_, hS, hcl, ?_, Set.subset_univ _, ?_, ?_, ?_, ?_⟩
  · unfold F; fun_prop
  · rw [hcl]; exact hTc
  · rw [hS]; simp
  · simp [u, F]
  · intro z hz
    rw [hcl] at hz
    obtain ⟨h0, _⟩ := hz
    simp [u, F, sq, h0]
    nlinarith [sq_nonneg z.im]
  · refine ⟨Complex.I / 2, ?_, ?_⟩
    · rw [hS]
      simp [abs_of_pos]
      norm_num
    · simp [u, F, sq]
