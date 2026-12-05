import OMAStatements.S_arxiv_2202_12034

open OMA.S_arxiv_2202_12034 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _ x
  let Δ := LatticeHull A
  let l : Point n →ₗ[ℝ] ℝ :=
    { toFun := fun a => -dotProduct a x
      map_add' := fun a b => by simp [add_dotProduct, add_comm]
      map_smul' := fun r a => by
        simp [dotProduct, Finset.mul_sum, mul_assoc] }
  let E := l.toContinuousLinearMap.toExposed Δ
  constructor
  · rintro ⟨a, ha, b, hb, hab, hmin⟩
    have memE (v : Point n) (hv : v ∈ Δ) (hm : ∀ w ∈ Δ, dotProduct v x ≤ dotProduct w x) :
        v ∈ E := ⟨hv, fun w hw => neg_le_neg (hm w hw)⟩
    refine ⟨E, ContinuousLinearMap.toExposed.isExposed, fun hs =>
      hab (hs (memE a ha (fun w hw => (hmin w hw).1))
        (memE b hb (fun w hw => (hmin w hw).2))), ?_⟩
    intro v hv w hw
    exact neg_le_neg_iff.mp (hv.2 w hw)
  · rintro ⟨F, hF, hsub, hcone⟩
    obtain ⟨a, ha, b, hb, hab⟩ := not_subsingleton_iff.mp hsub
    exact ⟨a, hF.subset ha, b, hF.subset hb, hab, fun w hw =>
      ⟨hcone a ha w hw, hcone b hb w hw⟩⟩
