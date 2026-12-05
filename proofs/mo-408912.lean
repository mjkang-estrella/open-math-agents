import OMAStatements.S_mo_408912

open OMA.S_mo_408912 in
theorem OMA.solution : type_of% @OMA.S_mo_408912.main := by
  classical
  intro A _ _
  let m : MeasurableSpace A :=
    { MeasurableSet' := fun s => ∃ c : SumCode A, c.eval = s
      measurableSet_empty := ⟨SumCode.openSet ∅ isOpen_empty, rfl⟩
      measurableSet_compl := by
        rintro s ⟨c, rfl⟩
        exact ⟨.complement c, rfl⟩
      measurableSet_iUnion := by
        intro s h
        choose c hc using h
        exact ⟨.union c, by simp [SumCode.eval, hc]⟩ }
  refine ⟨m, fun _ => Iff.rfl, ⟨?_, ?_⟩, ?_⟩
  · exact fun s hs => ⟨.openSet s hs, rfl⟩
  · rintro s t ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨.add c d, rfl⟩
  · intro n hn s hs
    obtain ⟨c, rfl⟩ := hs
    letI := n
    induction c with
    | openSet s hs => exact hn.1 s hs
    | complement c hc => exact hc.compl
    | union c hc => exact MeasurableSet.iUnion hc
    | add c d hc hd => exact hn.2 _ _ hc hd
