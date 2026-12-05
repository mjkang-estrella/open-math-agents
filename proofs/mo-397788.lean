import OMAStatements.S_mo_397788

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω _ μ _ ℱ X p hp hp' hX hmem
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hmeas := fun n => (hmem n).aestronglyMeasurable
  constructor
  · rintro ⟨Y,hY,ht⟩
    refine ⟨hmeas,unifIntegrable_of_tendsto_Lp hp hp' hmem hY ht,?_⟩
    have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hmem Y hY).mpr ht
    obtain ⟨C,hC⟩ := ht'.nnnorm.bddAbove_range
    refine ⟨C,fun n => ?_⟩
    have hb := hC (Set.mem_range_self n)
    change ‖(hmem n).toLp (X n)‖₊ ≤ C at hb
    rw [Lp.nnnorm_toLp] at hb
    rwa [← ENNReal.coe_toNNReal (hmem n).2.ne, ENNReal.coe_le_coe]
  · intro hu
    obtain ⟨C,hC⟩ := hu.2.2
    have ha := hX.ae_tendsto_limitProcess (R := C) (fun n =>
      (eLpNorm_le_eLpNorm_of_exponent_le hp (hmeas n)).trans (hC n))
    have hlim := hu.memLp_of_ae_tendsto ha
    exact ⟨_,hlim,tendsto_Lp_finite_of_tendsto_ae hp hp' hmeas hlim hu.2.1 ha⟩

