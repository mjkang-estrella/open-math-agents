import OMAStatements.S_mo_225408

theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · rintro hd S hs ⟨g,rfl⟩
    apply eq_top_iff.mpr
    intro x _
    exact (closure_minimal (by rintro _ ⟨a,rfl⟩; exact (g a).property) hs) (hd x)
  · intro hall
    let T := f.toAlgHom.range.topologicalClosure
    have hmem (x : A) : f x ∈ T := f.toAlgHom.range.le_topologicalClosure ⟨x,rfl⟩
    let g : A →A[R] T := ⟨f.toAlgHom.codRestrict T hmem, f.continuous.subtype_mk hmem⟩
    have ht := hall T f.toAlgHom.range.isClosed_topologicalClosure ⟨g,rfl⟩
    intro x
    change x ∈ T
    simp [ht]
