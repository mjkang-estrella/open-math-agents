import OMAStatements.S_mo_312107

open OMA.S_mo_312107

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  classical
  intro n _ parts _
  let W := withinBlockSpan parts
  have hdiff (c : Fin 3) (i j : Fin n) (x : Placement n) :
      lineDifference c i j x = 0 ↔ lineValue c (x i) = lineValue c (x j) := by
    simp [lineDifference, sub_eq_zero]
  have hrel (c : Fin 3) (i j : Fin n) (h : (parts c).r i j) :
      lineDifference c i j ∈ W := Submodule.subset_span ⟨c, i, j, h, rfl⟩
  have hW (x : Placement n) (hx : ∀ c i j, (parts c).r i j →
      lineDifference c i j x = 0) : x ∈ W.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro f hf
    let ev : Module.Dual ℝ (Placement n) →ₗ[ℝ] ℝ := Module.Dual.eval ℝ (Placement n) x
    have hle : W ≤ LinearMap.ker ev := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, i, j, hij, rfl⟩
      exact LinearMap.mem_ker.2 (hx c i j hij)
    exact LinearMap.mem_ker.1 (hle hf)
  constructor
  · rintro ⟨x, hx⟩ c i j hn hf
    have hp := hW x (fun c i j h => (hdiff c i j x).2 ((hx c i j).1 h))
    exact hn ((hx c i j).2 ((hdiff c i j x).1
      ((Submodule.mem_dualCoannihilator x).1 hp _ hf)))
  · intro hn
    let V := W.dualCoannihilator
    let J := {a : Fin 3 × Fin n × Fin n // ¬ (parts a.1).r a.2.1 a.2.2}
    let f (a : J) : V →ₗ[ℝ] ℝ :=
      (lineDifference a.1.1 a.1.2.1 a.1.2.2).comp V.subtype
    have hproper (a : J) : LinearMap.ker (f a) ≠ ⊤ := by
      intro he
      have hmem : lineDifference a.1.1 a.1.2.1 a.1.2.2 ∈ V.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        have hker : (⟨x, hx⟩ : V) ∈ LinearMap.ker (f a) := by
          rw [he]
          exact Submodule.mem_top
        exact LinearMap.mem_ker.1 hker
      have hdual : V.dualAnnihilator = W := by
        exact Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [hdual] at hmem
      exact hn _ _ _ a.property hmem
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun a : J => LinearMap.ker (f a)) hproper
    refine ⟨x, fun c i j => ⟨?_, ?_⟩⟩
    · intro hij
      exact (hdiff c i j x).1 ((Submodule.mem_dualCoannihilator (x : Placement n)).1 x.property _ (hrel c i j hij))
    · intro he
      by_contra hij
      exact hx ⟨(c, i, j), hij⟩ (LinearMap.mem_ker.2 ((hdiff c i j x).2 he))
