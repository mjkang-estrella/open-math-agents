import OMAStatements.S_mo_397000

open MeasureTheory Metric Set OMA.S_mo_397000 in
theorem OMA.solution : type_of% @OMA.S_mo_397000.main := by
  intro X _ _ _ _ _ r hr
  have one_le_cover (ε : ℝ) : 1 ≤ openCoveringNumber X ε := by
    unfold openCoveringNumber
    refine le_iInf fun n => le_iInf fun hn => le_iInf fun _ => ?_
    exact_mod_cast (show 1 ≤ n from hn)
  constructor
  · constructor
    · rintro ⟨C, _, hupper⟩ x ε hε
      by_contra hfin
      let μ : Measure X := μH[r]
      let radius (n : ℕ) := ε / ((n : ℝ) + 1)
      let B (n : ℕ) := ball x (radius n)
      have hpos (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
      have hanti : Antitone B := by
        intro i j hij
        apply ball_subset_ball
        dsimp [radius]
        have hcast : (i : ℝ) ≤ j := by exact_mod_cast hij
        gcongr
      have hInter : (⋂ n, B n) = {x} := by
        ext y
        constructor
        · intro hy
          by_contra hne
          have hd : 0 < dist y x := dist_pos.mpr (by simpa using hne)
          obtain ⟨n, hn⟩ := exists_nat_gt (ε / dist y x)
          have hmul := (div_lt_iff₀ hd).mp hn
          have hd' : radius n < dist y x := by
            apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
            nlinarith
          exact (not_lt_of_ge hd'.le) (mem_ball.mp (mem_iInter.mp hy n))
        · intro hy
          obtain rfl : y = x := mem_singleton_iff.mp hy
          exact mem_iInter.mpr fun n => mem_ball_self (hpos n)
      have hμ := hanti.measure_iInter (μ := μ)
        (fun n => (measurableSet_ball : MeasurableSet (B n)).nullMeasurableSet)
        ⟨0, by simpa [μ, B, radius] using hfin⟩
      have hle : 1 ≤ (C : ENNReal) * ⨅ n, μ (B n) := by
        rw [ENNReal.mul_iInf (fun htop => (ENNReal.coe_ne_top htop).elim)]
        refine le_iInf fun n => (one_le_cover (radius n)).trans ((hupper _ (hpos n)).trans ?_)
        gcongr
        exact iInf_le (fun y : X => μ (ball y (radius n))) x
      letI : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff X hr
      rw [← hμ, hInter, measure_singleton, mul_zero] at hle
      exact (not_le_of_gt zero_lt_one) hle
    · intro h
      refine ⟨1, by norm_num, fun ε hε => ?_⟩
      simp [h _ ε hε]
  · rintro ⟨κ, ε₀, hκ, hε₀, h⟩
    let q := (1 / (2 * κ)) ^ r⁻¹
    let ε := min (ε₀ / 2) q
    have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
    have hε : 0 < ε := lt_min (by linarith) hq
    have hε' : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
    have hpow : ε ^ r ≤ q ^ r := Real.rpow_le_rpow hε.le (min_le_right _ _) hr.le
    have hqpow : q ^ r = 1 / (2 * κ) := Real.rpow_inv_rpow (by positivity) hr.ne'
    have hκpow := mul_le_mul_of_nonneg_left (hpow.trans_eq hqpow) hκ.le
    have hhalf : κ * (1 / (2 * κ)) = 1 / 2 := by field_simp [hκ.ne']
    rw [hhalf] at hκpow
    have hlt : ENNReal.ofReal (κ * ε ^ r) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      linarith
    exact (not_le_of_gt hlt) ((one_le_cover ε).trans (h ε ⟨hε, hε'⟩))
