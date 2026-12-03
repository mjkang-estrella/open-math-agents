import OMAStatements.S_arxiv_2504_00260

open OMA.S_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hi T
  let A := rootMap C q d
  let B := T.toAddMonoidHom.comp A
  have hB : Function.Injective B := T.injective.comp hi
  let order : PartialOrder (Monomial I) :=
    { le := Precedes B
      lt := fun x y => Precedes B x y ∧ ¬ Precedes B y x
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun x => ⟨0,by simp,by simp⟩
      le_trans := by
        rintro x y z ⟨c,hc,he⟩ ⟨e,he',hf⟩
        refine ⟨c+e, fun i => add_nonpos (hc i) (he' i), ?_⟩
        rw [map_add,← he,← hf]
        abel
      le_antisymm := by
        rintro x y ⟨c,hc,he⟩ ⟨e,he',hf⟩
        have hz : c+e=0 := hB (by rw [map_add,map_zero,← he,← hf]; abel)
        have hcz : c=0 := by
          ext i
          have hsum : c i + e i = 0 := congrArg (fun f : Monomial I => f i) hz
          have hle : 0 ≤ c i := by linarith [he' i]
          simpa using le_antisymm (hc i) hle
        rw [hcz,map_zero,sub_eq_zero] at he
        exact he.symm }
  refine ⟨order,fun x y => ⟨Iff.rfl,?_⟩⟩
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,?_⟩
    have h := congrArg T.symm he
    simpa [map_sub, B] using h
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,?_⟩
    have h := congrArg T he
    simpa [map_sub] using h
