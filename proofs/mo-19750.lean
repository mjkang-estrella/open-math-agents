import OMAStatements.S_mo_19750

open MeasureTheory OMA.S_mo_19750

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  dsimp only
  have block (s n : ℕ) (w : Fin n → T) :
      blockProb μ (fun n x => π (Y n x)) s w = liftedProb μ Y π s w := by
    let V := {v : Fin n → S // ∀ i, π (v i) = w i}
    have hu : blockEvent (fun n x => π (Y n x)) s w = ⋃ v : V, blockEvent Y s v.val := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hx
        exact ⟨⟨fun i => Y (s + i.val) x, hx⟩, fun _ => rfl⟩
      · rintro ⟨v, hv⟩ i
        exact (congrArg π (hv i)).trans (v.property i)
    have hd : Pairwise (fun v u : V => Disjoint (blockEvent Y s v.val) (blockEvent Y s u.val)) := by
      intro v u hne
      apply Set.disjoint_left.mpr
      intro x hv hu
      apply hne
      exact Subtype.ext (funext fun i => (hv i).symm.trans (hu i))
    have hm (v : V) : MeasurableSet (blockEvent Y s v.val) := by
      have he : blockEvent Y s v.val = ⋂ i : Fin n, (Y (s + i.val)) ⁻¹' {v.val i} := by
        ext x
        simp [blockEvent]
      rw [he]
      exact MeasurableSet.iInter (fun i => hY _ (measurableSet_singleton (v.val i)))
    unfold blockProb liftedProb
    rw [hu, measure_iUnion hd hm]
    rfl
  refine ⟨block, ?_⟩
  unfold isMarkov
  simp only [block]
