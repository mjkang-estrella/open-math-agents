import OMAStatements.S_mo_478796

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_478796.main := by
  intro Ω _ μ _ K f _ _ hintegrable
  constructor
  · intro hz y
    let g : Ω → ℝ := fun x => K x y * f x
    have htest (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ⊤) :
        IntegrableOn g s μ ∧ (∫ x in s, g x ∂μ) = 0 := by
      let h := s.indicator (fun _ : Ω => (1 : ℝ))
      have hmem : MemLp h 2 μ := memLp_indicator_const _ hs _ (Or.inr hfin.ne)
      have heq : (fun x => K x y * f x * h x) = s.indicator g := by
        funext x
        by_cases hx : x ∈ s <;> simp [h, g, hx]
      have hi := hintegrable h hmem y
      have hzero := hz h hmem y
      rw [heq] at hi hzero
      exact ⟨(integrable_indicator_iff hs).mp hi, (integral_indicator hs).symm.trans hzero⟩
    exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s hs hf => (htest s hs hf).1) (fun s hs hf => (htest s hs hf).2)
  · intro hz h _ y
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hz y] with x hx
        simp [hx]
      _ = 0 := integral_zero _ _
