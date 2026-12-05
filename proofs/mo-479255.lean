import OMAStatements.S_mo_479255

open OMA.S_mo_479255

theorem OMA.solution : type_of% @OMA.S_mo_479255.main := by
  let arity : Fin 1 → ℕ := fun _ => 1
  let e : HalfEdge arity := ⟨0, 0⟩
  have he : e ∈ (Finset.univ : Finset (HalfEdge arity)) \ ∅ := by simp
  refine ⟨1, arity, ∅, by decide, fun _ => by decide, ⟨e, he⟩, ?_⟩
  rintro ⟨edges, h⟩
  have hempty : edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
    have hlt := h.1 y hy
    have h' : y.1.1 = y.2.1 := Subsingleton.elim _ _
    exact (lt_irrefl _ (h' ▸ hlt))
  rw [← h.2.2.2.2, hempty] at he
  simpa using he
