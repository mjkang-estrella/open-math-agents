import OMAStatements.S_mo_171442

open OMA.S_mo_171442 in
theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hb hm _ s
  have hle (r : ℝ) : b s * r - Psi b r ≤ b s * s - Psi b s := by
    have add (u v : ℝ) := intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable (μ := MeasureTheory.volume) 0 u) (hb.intervalIntegrable u v)
    unfold Psi
    rcases le_total s r with h | h
    · have aux := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
        (f := fun _ : ℝ => b s) (g := b) (intervalIntegrable_const) (hb.intervalIntegrable s r)
        (fun t ht => hm ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at aux
      nlinarith [add s r]
    · have aux := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
        (f := b) (g := fun _ : ℝ => b s) (hb.intervalIntegrable r s) (intervalIntegrable_const)
        (fun t ht => hm ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at aux
      nlinarith [add r s]
  have hstar : PsiStar b (b s) = b s * s - Psi b s := by
    apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt hle
    intro y hy
    exact ⟨s,hy⟩
  rw [hstar]
  ring
