import OMAStatements.S_mo_278914

open Set OMA.S_mo_278914

theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · intro h
    refine ⟨nonempty_iff_univ_nonempty.mpr h.1, ?_⟩
    intro g
    let U : Set X := {x | (g x).1.1}
    let V : Set X := {x | (g x).1.2}
    have h₁ : Continuous (fun x => (g x).1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp g.continuous)
    have h₂ : Continuous (fun x => (g x).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp g.continuous)
    have hU : IsOpen U := by simpa [U, preimage] using isOpen_singleton_true.preimage h₁
    have hV : IsOpen V := by simpa [V, preimage] using isOpen_singleton_true.preimage h₂
    by_cases hV' : V.Nonempty
    · right
      have hU' (x : X) : ¬ (g x).1.1 := by
        intro hx
        obtain ⟨z, _, hu, hv⟩ := h.2 U V hU hV (by simpa using (show U.Nonempty from ⟨x,hx⟩))
          (by simpa using hV')
        exact (g z).2 ⟨hu,hv⟩
      refine ⟨⟨_,h₂⟩, ?_⟩
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact Prod.ext (propext ⟨False.elim, hU' x⟩) rfl
    · left
      refine ⟨⟨_,h₁⟩, ?_⟩
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact Prod.ext rfl (propext ⟨False.elim, fun hx => hV' ⟨x,hx⟩⟩)
  · rintro ⟨hX, h⟩
    refine ⟨nonempty_iff_univ_nonempty.mp hX, ?_⟩
    intro U V hU hV hUne hVne
    by_contra! he
    have hdisj (x : X) : ¬ (x ∈ U ∧ x ∈ V) := by
      intro hx
      have hmem : x ∈ univ ∩ (U ∩ V) := ⟨mem_univ x,hx⟩
      rw [he] at hmem
      exact hmem
    let g : C(X,Fork) :=
      ⟨fun x => ⟨(x ∈ U, x ∈ V), hdisj x⟩,
        ((continuous_Prop.2 hU).prodMk (continuous_Prop.2 hV)).subtype_mk _⟩
    obtain ⟨f, hf⟩ | ⟨f, hf⟩ := h g
    · obtain ⟨x,_,hx⟩ := hVne
      have heq : False = (x ∈ V) := congrArg (fun k : C(X,Fork) => (k x).1.2) hf
      exact heq.symm ▸ hx
    · obtain ⟨x,_,hx⟩ := hUne
      have heq : False = (x ∈ U) := congrArg (fun k : C(X,Fork) => (k x).1.1) hf
      exact heq.symm ▸ hx
