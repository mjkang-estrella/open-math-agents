import OMAStatements.S_mo_242803

open CategoryTheory CategoryTheory.Limits Category

theorem OMA.solution : type_of% @OMA.S_mo_242803.main := by
  intro C _ _ _ J _ S X Y P f g a b _ hpush
  have w : CommSq (biproduct.map f) (biproduct.map g) (biproduct.map a) (biproduct.map b) := by
    constructor
    apply biproduct.hom_ext'
    intro j
    simpa using congrArg (fun k => k ≫ biproduct.ι P j) (hpush j).w
  let component (t : PushoutCocone (biproduct.map f) (biproduct.map g)) (j : J) : P j ⟶ t.pt :=
    (hpush j).desc (biproduct.ι X j ≫ t.inl) (biproduct.ι Y j ≫ t.inr) (by
      have hh := congrArg (fun k => biproduct.ι S j ≫ k) t.condition
      simpa [← Category.assoc] using hh)
  let d (t : PushoutCocone (biproduct.map f) (biproduct.map g)) : (⨁ P) ⟶ t.pt :=
    biproduct.desc (component t)
  apply IsPushout.of_isColimit' w
  refine PushoutCocone.IsColimit.mk _ d ?_ ?_ ?_
  · intro t
    apply biproduct.hom_ext'
    intro j
    change biproduct.ι X j ≫ biproduct.map a ≫ d t = biproduct.ι X j ≫ t.inl
    simp [d, component]
  · intro t
    apply biproduct.hom_ext'
    intro j
    change biproduct.ι Y j ≫ biproduct.map b ≫ d t = biproduct.ι Y j ≫ t.inr
    simp [d, component]
  · intro t u hu hv
    apply biproduct.hom_ext'
    intro j
    apply (hpush j).hom_ext
    · change biproduct.map a ≫ u = _ at hu
      have hh := congrArg (fun k => biproduct.ι X j ≫ k) hu
      simpa [d, component] using hh
    · change biproduct.map b ≫ u = _ at hv
      have hh := congrArg (fun k => biproduct.ι Y j ≫ k) hv
      simpa [d, component] using hh
