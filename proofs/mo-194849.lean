import OMAStatements.S_mo_194849

open OMA.S_mo_194849 in
theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  refine ⟨fun g h => ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [rho, rhoFun] <;> ring
  · apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [rho, rhoFun]
  · have hinv : invariants rho ≤ Submodule.span ℝ {(Pi.single 0 1 : V)} := by
      intro v hv
      have hv' : ∀ g, rho g v = v := by
        intro g
        have := (Submodule.mem_iInf _).mp hv g
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
        exact this
      have h1 := congrFun (hv' (Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)))) 0
      have h2 := congrFun (hv' (Multiplicative.ofAdd ((0 : ℝ), (1 : ℝ)))) 0
      simp [rho, rhoFun] at h1 h2
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [h1, h2]
    have hdual : Submodule.span ℝ (Set.range ![(LinearMap.proj 1 : Module.Dual ℝ V),
        (LinearMap.proj 2 : Module.Dual ℝ V)]) ≤ dualInvariants rho := by
      rw [Submodule.span_le]
      rintro φ ⟨i, rfl⟩
      rw [SetLike.mem_coe, dualInvariants, Submodule.mem_iInf]
      intro g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      apply LinearMap.ext; intro v
      fin_cases i <;> simp [dualMap, rho, rhoFun]
    have hli : LinearIndependent ℝ ![(LinearMap.proj 1 : Module.Dual ℝ V),
        (LinearMap.proj 2 : Module.Dual ℝ V)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have e1 := LinearMap.congr_fun hst (Pi.single 1 1)
      have e2 := LinearMap.congr_fun hst (Pi.single 2 1)
      simp at e1 e2
      exact ⟨e1, e2⟩
    have hle1 : Module.finrank ℝ (invariants rho) ≤ 1 := by
      calc Module.finrank ℝ (invariants rho) ≤ Module.finrank ℝ (Submodule.span ℝ {(Pi.single 0 1 : V)}) :=
            Submodule.finrank_mono hinv
        _ = 1 := finrank_span_singleton (by intro h; have := congrFun h 0; simp at this)
    have hge2 : 2 ≤ Module.finrank ℝ (dualInvariants rho) := by
      have := Submodule.finrank_mono hdual
      rw [finrank_span_eq_card hli] at this
      simpa using this
    omega
