import OMAStatements.S_mo_162747

theorem OMA.solution : type_of% @OMA.S_mo_162747.main := by
  let S : Subring ℝ := (Int.castRingHom ℝ).range
  have htwo : ¬ IsUnit (2 : S) := by
    intro hunit
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hunit
    obtain ⟨n, hn⟩ := y.prop
    change (n : ℝ) = (y : ℝ) at hn
    have he : (2 : ℝ) * (y : ℝ) = 1 := congrArg Subtype.val hy
    rw [← hn] at he
    have hi : (2 : ℤ) * n = 1 := by exact_mod_cast he
    omega
  let J : Ideal S := Ideal.span {(2 : S)}
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring J (Ideal.span_singleton_ne_top htwo)
  refine ⟨V.toSubring, ?_, inferInstanceAs (IsFractionRing V ℝ)⟩
  have hm : (2 : ℝ) ∈ V.nonunits :=
    hV ⟨2, Ideal.subset_span rfl, rfl⟩
  have hni : (2 : ℝ)⁻¹ ∉ V := by
    have hm' : ((2 : ℝ)⁻¹)⁻¹ ∈ V.nonunits := by simpa only [inv_inv] using hm
    exact (V.inv_mem_nonunits_iff.mp hm').resolve_left (by norm_num)
  intro ht
  apply hni
  change (2 : ℝ)⁻¹ ∈ V.toSubring
  rw [ht]
  trivial
