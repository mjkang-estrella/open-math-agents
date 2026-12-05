import OMAStatements.S_arxiv_2402_04468

open OMA.S_arxiv_2402_04468

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_04468.main := by
  intro k V _ _ _ Q Δ H hQQ hQΔ hΔΔ
  let Z := LinearMap.ker Q
  let B := boundaries Q
  have cycle (v : Z) : Δ v ∈ Z := by
    change Q (Δ v) = 0
    have hz : Q v = 0 := v.2
    simpa [hz] using hQΔ v
  let d : Z →ₗ[k] Z := (Δ.comp Z.subtype).codRestrict Z cycle
  let p := B.mkQ
  have hb : B ≤ LinearMap.ker (p.comp d) := by
    intro v hv
    obtain ⟨x, hx⟩ : ∃ x, Q x = (v : V) := hv
    change p (d v) = 0
    have h : d v ∈ B := by
      change (Δ (v : V)) ∈ LinearMap.range Q
      refine ⟨-Δ x, ?_⟩
      rw [map_neg, ← hx]
      exact neg_eq_of_add_eq_zero_left (by simpa [add_comm] using hQΔ x)
    exact (Submodule.Quotient.mk_eq_zero B).mpr h
  let D := B.liftQ (p.comp d) hb
  have hD (v : Z) : D (p v) = p (d v) := rfl
  refine ⟨D, fun v w h => ?_, ?_⟩
  · change D (p v) = p w
    rw [hD, show d v = w from Subtype.ext h]
  · apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := B.mkQ_surjective y
    change D (D (p v)) = 0
    rw [hD, hD]
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    change Δ (Δ (v : V)) ∈ LinearMap.range Q
    refine ⟨H v, ?_⟩
    have hz : Q v = 0 := v.2
    simpa [hz] using (hΔΔ v).symm
