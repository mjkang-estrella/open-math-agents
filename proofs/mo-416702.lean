import OMAStatements.S_mo_416702

open Polynomial OMA.S_mo_416702 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hc1 : c < 1 := by norm_num [c]
  let a := sInf (thresholds c)
  have ha : 0 < a := h c hc hc1
  have bdd : BddBelow (thresholds c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, s, _, _, _, rfl⟩
    unfold threshold
    let S : Set ℝ := {t | 0 ≤ t ∧ ∀ z, t * boundary c m s z ≤ 1}
    change 0 ≤ sSup S
    by_cases hs : BddAbove S
    · exact le_csSup hs ⟨le_rfl, by simp⟩
    · simp [Real.sSup_of_not_bddAbove hs]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / a)
  have hmul : 1 < m * a := (div_lt_iff₀ ha).mp hm
  have hm0 : 0 < m := by
    by_contra! h₀
    have hm' : m = 0 := Nat.eq_zero_of_le_zero h₀
    norm_num [hm'] at hmul
  let s : Polynomial ℂ := X ^ m
  let b := boundary c m s
  have hb : b (some 0) = (m : ℝ) + c := by
    have he : (X ^ m : Polynomial ℂ).rootMultiplicity 0 = m := by
      simpa using (rootMultiplicity_X_sub_C_pow (0 : ℂ) m)
    simp [b, boundary, sectionDivisor, s, he]
  have ht : threshold b ∈ thresholds c :=
    ⟨m, s, hm0, pow_ne_zero _ X_ne_zero, by simp [s], rfl⟩
  have hbpos : 0 < (m : ℝ) + c := by positivity
  have hupper : threshold b ≤ 1 / ((m : ℝ) + c) := by
    apply csSup_le
    · exact ⟨0, le_rfl, by simp⟩
    · intro d hd
      have hd' := hd.2 (some 0)
      rw [hb] at hd'
      exact (le_div_iff₀ hbpos).2 hd'
  have hle : a * ((m : ℝ) + c) ≤ 1 :=
    (le_div_iff₀ hbpos).mp ((csInf_le bdd ht).trans hupper)
  nlinarith only [hle, hmul, mul_pos hc ha]
