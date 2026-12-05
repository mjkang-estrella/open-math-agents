import OMAStatements.S_mo_419454

open OMA.S_mo_419454

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  have h₁ : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by decide
  have h₂ : Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) = 13 := by decide
  have h₃ : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by decide
  refine ⟨h₁ ▸ Ideal.subset_span (Set.mem_singleton _), h₂, ?_⟩
  rw [h₂, Zsqrtd.norm_one]
  change (13 : GaussianInt) - 1 ∉ I
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
  have he := congrArg Zsqrtd.norm hk
  have h₄ : Zsqrtd.norm (12 : GaussianInt) = 144 := by decide
  have he' : (144 : ℤ) = 10 * Zsqrtd.norm k := by
    simpa [Zsqrtd.norm_mul, h₃, h₄, show (13 : GaussianInt) - 1 = 12 by decide] using he
  omega
