import OMAStatements.S_arxiv_2309_14648

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  intro Ω nx nz γ z
  classical
  set v : (Fin nz → ℝ) → Fin (nx + 1) → ℝ := fun w => γ *ᵥ w with hv
  have hvc : ∀ i, Continuous fun w => v w i := by
    intro i
    simp only [hv, Matrix.mulVec, dotProduct]
    fun_prop
  let p : (Fin nz → ℝ) → ℕ → Prop := fun w k => ∃ h : k < nx + 1, ∀ i, |v w i| ≤ |v w ⟨k, h⟩|
  have hp : ∀ w, ∃ k, p w k := by
    intro w
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v w i|) Finset.univ_nonempty
    exact ⟨i.val, i.isLt, fun i' => hi i' (Finset.mem_univ _)⟩
  have hm : ∀ k, MeasurableSet {w | p w k} := by
    intro k
    by_cases hk : k < nx + 1
    · have : {w | p w k} = ⋂ i, {w | |v w i| ≤ |v w ⟨k, hk⟩|} := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_iInter, p]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hk, h⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le ((hvc i).abs.measurable) ((hvc _).abs.measurable)
    · have : {w | p w k} = ∅ := by
        ext w; simp only [Set.mem_setOf_eq, p, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, _⟩; exact hk h
      rw [this]; exact MeasurableSet.empty
  have hN : Measurable fun w => Nat.find (hp w) := measurable_find hp hm
  let J : (Fin nz → ℝ) → Fin (nx + 1) := fun w => ⟨Nat.find (hp w) % (nx + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hJ : Measurable J := (measurable_from_nat (f := fun k : ℕ => (⟨k % (nx + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (nx + 1)))).comp hN
  have hJspec : ∀ w i, |v w i| ≤ |v w (J w)| := by
    intro w i
    obtain ⟨h, hspec⟩ := Nat.find_spec (hp w)
    have : J w = ⟨Nat.find (hp w), h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [this]; exact hspec i
  let B : (Fin nz → ℝ) → ℝ := fun w => if 0 ≤ v w (J w) then 1 else -1
  have hBset : MeasurableSet {w | 0 ≤ v w (J w)} := by
    have : {w | 0 ≤ v w (J w)} = ⋃ i, (J ⁻¹' {i} ∩ {w | 0 ≤ v w i}) := by
      ext w; simp
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (hJ (measurableSet_singleton i)).inter (measurableSet_le measurable_const (hvc i).measurable)
  have hB : Measurable B := Measurable.ite hBset measurable_const measurable_const
  have hz : @Measurable Ω (Fin nz → ℝ) (MeasurableSpace.comap z inferInstance) inferInstance z :=
    comap_measurable z
  refine ⟨B ∘ z, J ∘ z, hB.comp hz, hJ.comp hz, fun ω => ⟨?_, ?_⟩⟩
  · simp only [Function.comp_apply, B]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hnorm : ‖γ *ᵥ z ω‖ = |v (z ω) (J (z ω))| := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
        rw [Real.norm_eq_abs]; exact hJspec (z ω) i
      · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (γ *ᵥ z ω) _
    rw [hnorm]
    simp only [Function.comp_apply, B]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
