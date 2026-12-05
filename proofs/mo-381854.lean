import OMAStatements.S_mo_381854

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  intro h
  set P : Measure ℝ := gaussianReal 0 1 with hP
  -- the nondegenerate Gaussian process Z t ω = ω, constant in t, with continuous paths
  set Z : (Fin 1 → ℝ) → ℝ → ℝ := fun _ ω => ω with hZdef
  -- a modification of Z with a jump at the index t = (ω)
  set X : (Fin 1 → ℝ) → ℝ → ℝ := fun t ω => ω + if ω = t 0 then 1 else 0 with hXdef
  have hpt : ∀ a : ℝ, P {a} = 0 := fun a =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  have hmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_id.add (Measurable.ite (measurableSet_singleton (t 0)) measurable_const
      measurable_const)
  have hZ : IsGaussianProcess Z P := by
    refine ⟨fun I => ⟨?_⟩⟩
    have : (fun ω : ℝ => I.restrict (Z · ω)) =
        (ContinuousLinearMap.pi (fun _ : I => ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] (I → ℝ)) := by
      funext ω
      rfl
    rw [this]
    infer_instance
  have hae : ∀ t, Z t =ᵐ[P] X t := by
    intro t
    refine measure_mono_null (fun ω hω => ?_) (hpt (t 0))
    rw [Set.mem_singleton_iff]
    by_contra hne
    apply hω
    show ω = ω + if ω = t 0 then 1 else 0
    rw [if_neg hne, add_zero]
  have hX : IsGaussianProcess X P := hZ.congr hae
  have hcont := (h 1 ℝ P X hmeas hX).mpr
    ⟨Z, fun _ => measurable_id, fun t => (hae t).symm,
      ae_of_all _ (fun _ => continuous_const)⟩
  obtain ⟨ω, hω⟩ := hcont.exists
  have hopen : IsOpen ((fun t => X t ω) ⁻¹' Set.Ioi (ω + 1 / 2)) := isOpen_Ioi.preimage hω
  have hmem : (fun _ : Fin 1 => ω) ∈ (fun t => X t ω) ⁻¹' Set.Ioi (ω + 1 / 2) := by
    simp [hXdef]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hin : (fun _ : Fin 1 => ω + ε / 2) ∈ Metric.ball (fun _ : Fin 1 => ω) ε := by
    rw [Metric.mem_ball, dist_pi_const, Real.dist_eq]
    rw [show ω + ε / 2 - ω = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have h2 := hball hin
  simp only [Set.mem_preimage, Set.mem_Ioi, hXdef] at h2
  have hne : ω ≠ ω + ε / 2 := by intro h; linarith
  rw [if_neg hne] at h2
  linarith
