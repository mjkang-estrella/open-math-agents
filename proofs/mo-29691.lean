import OMAStatements.S_mo_29691

open MeasureTheory Set OMA.S_mo_29691

theorem OMA.solution : type_of% @OMA.S_mo_29691.main := by
  let I := Icc (0 : ℝ) 1
  have hI : volume I = 1 := by simp [I, Real.volume_Icc]
  have hprod (A : Set ℝ) (hA : MeasurableSet A) (hsub : A ⊆ I) :
      volume (hatA A) = volume A * (1 - volume A) := by
    have hset : hatA A = A ×ˢ (I \ A) := by
      ext x
      change (x.1 ∈ I ∧ x.2 ∈ I ∧ x.1 ∈ A ∧ x.2 ∉ A) ↔
        x.1 ∈ A ∧ x.2 ∈ I ∧ x.2 ∉ A
      exact ⟨fun h => ⟨h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨hsub h.1, h.2.1, h.1, h.2.2⟩⟩
    have hle : volume A ≤ 1 := hI ▸ measure_mono hsub
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
      measure_sdiff hsub hA.nullMeasurableSet (ne_top_of_le_ne_top ENNReal.one_ne_top hle), hI]
  change (⨆ (A : Set ℝ) (_ : MeasurableSet A) (_ : A ⊆ I), volume (hatA A)) = 1 / 4
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun hA => iSup_le fun hsub => ?_
    rw [hprod A hA hsub]
    have hle : volume A ≤ 1 := hI ▸ measure_mono hsub
    have hfinite := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hs : 1 - volume A ≤ 1 := tsub_le_self
    have hs' := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hfinite hs') (by finiteness)).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    nlinarith [sq_nonneg ((volume A).toReal - 1 / 2)]
  · let A := Icc (0 : ℝ) (1 / 2)
    have hA : MeasurableSet A := measurableSet_Icc
    have hsub : A ⊆ I := Icc_subset_Icc_right (by norm_num)
    have hval : volume A = (1 : ENNReal) / 2 := by
      norm_num [A, Real.volume_Icc, ENNReal.ofReal_div_of_pos]
    have h : volume (hatA A) ≤
        (⨆ (B : Set ℝ) (_ : MeasurableSet B) (_ : B ⊆ I), volume (hatA B)) :=
      le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hsub le_rfl))
    apply le_trans ?_ h
    rw [hprod A hA hsub, hval]
    norm_num
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness))]
    norm_num
