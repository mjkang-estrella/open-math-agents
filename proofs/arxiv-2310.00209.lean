import OMAStatements.S_arxiv_2310_00209

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00209.main := by
  intro pPlus pMinus rhoPlus rhoMinus hd heq hrho hflux
  have hpm : pMinus = pPlus := funext fun x => (heq x).symm
  rw [hpm] at hflux
  have h0 : ∀ x, fderiv ℝ pPlus x = 0 := by
    intro x
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := hflux x v
    obtain ⟨h2, h3, h4⟩ := hrho x
    rw [div_eq_div_iff h2.ne' h3.ne'] at h1
    have : fderiv ℝ pPlus x v * (rhoMinus x - rhoPlus x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · simpa using h
    · exact absurd (sub_eq_zero.mp h).symm h4
  refine ⟨h0, pPlus 0, fun x => ?_⟩
  have := is_const_of_fderiv_eq_zero hd h0 x 0
  rw [hpm]
  exact ⟨this, this⟩
