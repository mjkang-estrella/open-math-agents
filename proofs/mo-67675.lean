import OMAStatements.S_mo_67675

open OMA.S_mo_67675 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_67675.main := by
  intro C hC
  constructor
  · rintro ⟨F, hF, hmap⟩
    let B (i : ℕ) (x : ℕ → Bool) := F x i
    have hm (i : ℕ) : Measurable (B i) := (measurable_pi_apply i).comp hF
    refine ⟨B, hm, ?_⟩
    intro μ hμ
    letI := hC μ hμ
    have coord (i : ℕ) : μ.map (B i) = fairCoin := by
      change μ.map ((Function.eval i) ∘ F) = fairCoin
      rw [← Measure.map_map (measurable_pi_apply i) hF, hmap μ hμ]
      exact Measure.infinitePi_map_eval _ _
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_, coord⟩
    simp_rw [coord]
    simpa only [B, cantorLebesgue] using (show μ.map (fun x i => B i x) = _ from hmap μ hμ)
  · rintro ⟨B, hB, h⟩
    refine ⟨fun x i => B i x, measurable_pi_lambda _ hB, ?_⟩
    intro μ hμ
    obtain ⟨hi, hm⟩ := h μ hμ
    simpa only [hm, cantorLebesgue] using hi.map_fun_eq_infinitePi_map hB
