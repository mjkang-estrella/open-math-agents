import OMAStatements.S_mo_196354

namespace OMA.S_mo_196354

open CategoryTheory CategoryTheory.Limits

private abbrev BC₂ : Groupoids := Grpd.of (SingleObj C₂)
private abbrev Point : Groupoids := Grpd.of (SingleObj PUnit)
private abbrev EmptyGroupoid : Groupoids := Grpd.of (Discrete PEmpty)
private abbrev PairGroupoid : Groupoids := Grpd.of (SingleObj (C₂ × C₂))

private instance : Subsingleton BC₂ := inferInstanceAs (Subsingleton (SingleObj C₂))
private instance : Subsingleton Point := inferInstanceAs (Subsingleton (SingleObj PUnit.{1}))
private instance : Subsingleton PairGroupoid :=
  inferInstanceAs (Subsingleton (SingleObj (C₂ × C₂)))

private def generator : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private lemma generator_ne_one : generator ≠ 1 := by decide

private lemma generator_sq : generator * generator = 1 := by decide

private lemma one_or_generator (g : C₂) : g = 1 ∨ g = generator := by
  have h : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  exact h (Multiplicative.toAdd g)

private def terminalMap (A : Groupoids) : A ⟶ Point :=
  (CategoryTheory.Functor.const A).obj (SingleObj.star PUnit.{1})

private lemma terminalMap_unique {A : Groupoids} (u v : A ⟶ Point) : u = v := by
  refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _) ?_
  intro i j p
  exact heq_of_eq (Subsingleton.elim (_ : PUnit.{1}) _)

private def flip : PairGroupoid ⟶ PairGroupoid :=
  (MulEquiv.prodComm : (C₂ × C₂) ≃* (C₂ × C₂)).toMonoidHom.toFunctor

private lemma flip_twice : flip ≫ flip = 𝟙 PairGroupoid := by
  refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _) ?_
  intro i j p
  rfl

private def pairAction : Equivariant where
  V := PairGroupoid
  ρ :=
    { toFun := fun g => if g = 1 then 𝟙 PairGroupoid else flip
      map_one' := if_pos rfl
      map_mul' := by
        intro g h
        rcases one_or_generator g with rfl | rfl
        · simp
        rcases one_or_generator h with rfl | rfl
        · simp
        simpa [generator_sq, generator_ne_one, End.mul_def] using flip_twice.symm }

private def pointAction : Equivariant := Action.trivial C₂ Point

private def axis (g : C₂) : C₂ →* C₂ × C₂ :=
  if g = 1 then (MonoidHom.id C₂).prod 1 else (1 : C₂ →* C₂).prod (MonoidHom.id C₂)

private def attachFunctor : (freeOrbit BC₂).V ⟶ PairGroupoid where
  obj _ := SingleObj.star (C₂ × C₂)
  map {i} _ f := axis i.1.as f.2
  map_id i := (axis i.1.as).map_one
  map_comp {i j k} f g := by
    have h : i.1.as = j.1.as := Discrete.eq_of_hom f.1
    change axis i.1.as (@Mul.mul C₂ _ g.2 f.2) = axis j.1.as g.2 * axis i.1.as f.2
    exact ((axis i.1.as).map_mul g.2 f.2).trans
      (congrArg (fun u : C₂ => axis u g.2 * axis i.1.as f.2) h)

private def attach : freeOrbit BC₂ ⟶ pairAction where
  hom := attachFunctor
  comm := by
    intro g
    refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim (α := PairGroupoid) _ _) ?_
    intro i j p
    apply heq_of_eq
    rcases one_or_generator g with rfl | rfl
    · change axis (1 * i.1.as) p.2 = axis i.1.as p.2
      rw [one_mul]
    · have hflip : pairAction.ρ generator = flip := if_neg (t := 𝟙 PairGroupoid) generator_ne_one
      have swapAxis (u : C₂) (m : C₂) :
          axis (generator * u) m = ((axis u m).2, (axis u m).1) := by
        rcases one_or_generator u with rfl | rfl
        · simp [axis, generator_ne_one] <;> rfl
        · simp [axis, generator_ne_one, generator_sq] <;> rfl
      have hmap := congrArg (fun F : PairGroupoid ⟶ PairGroupoid =>
        (F.map (X := SingleObj.star (C₂ × C₂)) (Y := SingleObj.star (C₂ × C₂))
          (axis i.1.as p.2) : C₂ × C₂)) hflip
      exact (swapAxis i.1.as p.2).trans hmap.symm

private def toPointAction (A : Equivariant) : A ⟶ pointAction where
  hom := terminalMap A.V
  comm _ := terminalMap_unique _ _

private lemma emptyFunctor_unique {T : Groupoids} [IsEmpty T] {U : Groupoids}
    (f g : T ⟶ U) : f = g := by
  apply CategoryTheory.Functor.ext
  · intro x
    exact isEmptyElim x
  · intro x
    exact isEmptyElim x

private instance : IsEmpty EmptyGroupoid := ⟨fun x => x.as.elim⟩

private def emptyFunctor (T : Groupoids) [IsEmpty T] (U : Groupoids) : T ⟶ U where
  obj := isEmptyElim
  map {i} _ _ := isEmptyElim i
  map_id i := isEmptyElim i
  map_comp {i} _ _ _ _ := isEmptyElim i

private lemma freeFixed (A : Groupoids) :
    IsFixedGroupoid (freeOrbit A) (emptyFunctor EmptyGroupoid (freeOrbit A).V) := by
  constructor
  · intro g
    apply emptyFunctor_unique
  · intro T q hq
    have : IsEmpty T := ⟨fun x => by
      have he := congrArg (fun F : T ⟶ (freeOrbit A).V => (F.obj x).1.as) (hq generator)
      change generator * (q.obj x).1.as = (q.obj x).1.as at he
      exact generator_ne_one (mul_right_cancel (he.trans (one_mul _).symm))⟩
    exact ⟨emptyFunctor T EmptyGroupoid, emptyFunctor_unique _ _, fun _ _ =>
      emptyFunctor_unique _ _⟩

private def diagonal : BC₂ ⟶ PairGroupoid :=
  ((MonoidHom.id C₂).prod (MonoidHom.id C₂)).toFunctor

private def firstProjection : PairGroupoid ⟶ BC₂ :=
  (MonoidHom.fst C₂ C₂).toFunctor

private lemma pairFixed : IsFixedGroupoid pairAction diagonal := by
  constructor
  · intro g
    refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim (α := PairGroupoid) _ _) ?_
    intro i j p
    apply heq_of_eq
    rcases one_or_generator g with rfl | rfl
    · rfl
    · change (if generator = 1 then 𝟙 PairGroupoid else flip).map (p, p) = (p, p)
      rw [if_neg generator_ne_one]
      rfl
  · intro T q hq
    refine ⟨q ≫ firstProjection, ?_, ?_⟩
    · refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim (α := PairGroupoid) _ _) ?_
      intro i j p
      apply heq_of_eq
      change ((q.map p : C₂ × C₂).1, (q.map p : C₂ × C₂).1) = q.map p
      have he := congrArg (fun F : T ⟶ PairGroupoid => (F.map p : C₂ × C₂)) (hq generator)
      change (if generator = 1 then 𝟙 PairGroupoid else flip).map (q.map p) = q.map p at he
      rw [if_neg generator_ne_one] at he
      have hs : (q.map p : C₂ × C₂).1 = (q.map p : C₂ × C₂).2 :=
        congrArg (fun m : C₂ × C₂ => m.2) he
      exact Prod.ext rfl hs
    · intro l hl
      have h := congrArg (fun F : T ⟶ PairGroupoid => F ≫ firstProjection) hl
      change (l ≫ diagonal) ≫ firstProjection = q ≫ firstProjection at h
      have hd : diagonal ≫ firstProjection = 𝟙 BC₂ := by
        refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim (α := BC₂) _ _) ?_
        intro i j p
        rfl
      simpa only [Category.assoc, hd, Category.comp_id] using h

private lemma pointFixed : IsFixedGroupoid pointAction (𝟙 Point) := by
  constructor
  · intro g
    apply terminalMap_unique
  · intro T q _
    exact ⟨q, terminalMap_unique _ _, fun _ _ => terminalMap_unique _ _⟩

private abbrev orbitObj {A : Groupoids} (g : C₂) (v : A) : (freeOrbit A).V :=
  (Discrete.mk g, v)

private abbrev orbitLoop (g m : C₂) :
    orbitObj (A := BC₂) g (SingleObj.star C₂) ⟶ orbitObj (A := BC₂) g (SingleObj.star C₂) :=
  (𝟙 (Discrete.mk g), m)

private lemma map_heq {A B : Groupoids} {F G : A ⟶ B} (h : F = G) {i j : A}
    (p : i ⟶ j) : HEq (F.map p) (G.map p) := by
  cases h
  rfl

private abbrev freeCollapse := freeOrbitMap (terminalMap BC₂)
private abbrev BoundaryCocone := PushoutCocone freeCollapse.hom attach.hom

private lemma leftObject_eq (s : BoundaryCocone) (g : C₂) :
    s.inl.obj (orbitObj (A := Point) g (SingleObj.star PUnit.{1})) =
      s.inr.obj (SingleObj.star (C₂ × C₂)) :=
  congrArg (fun F : (freeOrbit BC₂).V ⟶ s.pt =>
    F.obj (orbitObj (A := BC₂) g (SingleObj.star C₂))) s.condition

private lemma kills_axis (s : BoundaryCocone) (g m : C₂) :
    s.inr.map (X := SingleObj.star (C₂ × C₂)) (Y := SingleObj.star (C₂ × C₂))
      (axis g m) = 𝟙 (s.inr.obj (SingleObj.star (C₂ × C₂))) := by
  have hmap := map_heq s.condition (orbitLoop g m)
  have hleft : freeCollapse.hom.map (orbitLoop g m) =
      𝟙 (orbitObj (A := Point) g (SingleObj.star PUnit.{1})) := rfl
  change HEq (s.inl.map (freeCollapse.hom.map (orbitLoop g m)))
    (s.inr.map (X := SingleObj.star (C₂ × C₂)) (Y := SingleObj.star (C₂ × C₂)) (axis g m)) at hmap
  rw [hleft] at hmap
  have hids : HEq
      (𝟙 (s.inl.obj (orbitObj (A := Point) g (SingleObj.star PUnit.{1}))))
      (𝟙 (s.inr.obj (SingleObj.star (C₂ × C₂)))) := by
    rw [leftObject_eq s g]
  exact eq_of_heq (hmap.symm.trans ((heq_of_eq (s.inl.map_id _)).trans hids))

private lemma kills_all (s : BoundaryCocone) (m : C₂ × C₂) :
    s.inr.map (X := SingleObj.star (C₂ × C₂)) (Y := SingleObj.star (C₂ × C₂)) m =
      𝟙 (s.inr.obj (SingleObj.star (C₂ × C₂))) := by
  have hfirst := kills_axis s 1 m.1
  have hsecond := kills_axis s generator m.2
  let a : SingleObj.star (C₂ × C₂) ⟶ SingleObj.star (C₂ × C₂) := axis 1 m.1
  let b : SingleObj.star (C₂ × C₂) ⟶ SingleObj.star (C₂ × C₂) := axis generator m.2
  have he : a ≫ b = (show SingleObj.star (C₂ × C₂) ⟶ SingleObj.star (C₂ × C₂) from m) := by
    change axis generator m.2 * axis 1 m.1 = m
    simp [axis, generator_ne_one]
  calc
    _ = s.inr.map (a ≫ b) := s.inr.congr_map he.symm
    _ = s.inr.map a ≫ s.inr.map b := s.inr.map_comp a b
    _ = _ := by rw [hfirst, hsecond, Category.id_comp]

private lemma ordinaryPushout :
    IsPushout freeCollapse.hom attach.hom
      (terminalMap (freeOrbit Point).V) (terminalMap PairGroupoid) := by
  have e : freeCollapse.hom ≫ terminalMap (freeOrbit Point).V =
    attach.hom ≫ terminalMap PairGroupoid := terminalMap_unique _ _
  refine IsPushout.of_isColimit
    (PushoutCocone.isColimitAux' (PushoutCocone.mk _ _ e) ?_)
  intro s
  let z := s.inr.obj (SingleObj.star (C₂ × C₂))
  let l : Point ⟶ s.pt := (CategoryTheory.Functor.const (SingleObj PUnit.{1})).obj z
  refine ⟨l, ?_, ?_, ?_⟩
  · change terminalMap (freeOrbit Point).V ≫ l = s.inl
    have hobj (i : (freeOrbit Point).V) : s.inl.obj i = z := by
      have hi : i = orbitObj (A := Point) i.1.as (SingleObj.star PUnit.{1}) := by
        exact Prod.ext (by cases i.1; rfl) (Subsingleton.elim _ _)
      exact (congrArg s.inl.obj hi).trans (leftObject_eq s i.1.as)
    apply CategoryTheory.Functor.hext (fun i => (hobj i).symm)
    intro i j p
    have h : i = j := Prod.ext
      (congrArg Discrete.mk (Discrete.eq_of_hom p.1)) (Subsingleton.elim _ _)
    subst j
    have hp : p = 𝟙 i :=
      @Subsingleton.elim ((i.1 ⟶ i.1) × PUnit.{1}) _ p (𝟙 i)
    subst p
    change HEq (𝟙 z) (s.inl.map (𝟙 i))
    refine HEq.trans ?_ (heq_of_eq (s.inl.map_id i)).symm
    rw [hobj i]
  · change terminalMap PairGroupoid ≫ l = s.inr
    refine CategoryTheory.Functor.hext (F := terminalMap PairGroupoid ≫ l) (G := s.inr) ?_ ?_
    · intro i
      exact congrArg s.inr.obj (Subsingleton.elim (α := PairGroupoid) (SingleObj.star (C₂ × C₂)) i)
    · intro i j p
      have hi : i = SingleObj.star (C₂ × C₂) := Subsingleton.elim (α := PairGroupoid) _ _
      have hj : j = SingleObj.star (C₂ × C₂) := Subsingleton.elim (α := PairGroupoid) _ _
      subst i
      subst j
      change HEq (𝟙 z) (s.inr.map p)
      exact heq_of_eq (kills_all s p).symm
  · intro m _ hm
    have hobj : m.obj (SingleObj.star PUnit.{1}) = z :=
      congrArg (fun F : PairGroupoid ⟶ s.pt => F.obj (SingleObj.star (C₂ × C₂))) hm
    apply CategoryTheory.Functor.hext
      (fun i => (congrArg m.obj (Subsingleton.elim i (SingleObj.star PUnit.{1}))).trans hobj)
    intro i j p
    have h : i = j := Subsingleton.elim _ _
    subst j
    have hp : p = 𝟙 i := @Subsingleton.elim PUnit.{1} _ p (𝟙 i)
    subst p
    change HEq (m.map (𝟙 i)) (𝟙 z)
    refine HEq.trans (heq_of_eq (m.map_id i)) ?_
    have hi : i = SingleObj.star PUnit.{1} := Subsingleton.elim _ _
    rw [hi, hobj]

private lemma equivariantPushout :
    IsPushout freeCollapse attach (toPointAction (freeOrbit Point)) (toPointAction pairAction) := by
  apply IsPushout.of_map (Action.forget Groupoids C₂)
  · apply Action.hom_ext
    apply terminalMap_unique
  · exact ordinaryPushout

private lemma fixedSquare_not_pushout :
    ¬ IsPushout (emptyFunctor EmptyGroupoid EmptyGroupoid)
      (emptyFunctor EmptyGroupoid BC₂) (emptyFunctor EmptyGroupoid Point) (terminalMap BC₂) := by
  intro h
  let d : Point ⟶ BC₂ := h.desc (emptyFunctor _ _) (𝟙 BC₂) (emptyFunctor_unique _ _)
  have hd : terminalMap BC₂ ≫ d = 𝟙 BC₂ := h.inr_desc _ _ _
  have hg := congrArg (fun F : BC₂ ⟶ BC₂ =>
    (F.map (X := SingleObj.star C₂) (Y := SingleObj.star C₂) generator : C₂)) hd
  change d.map (𝟙 (SingleObj.star PUnit.{1})) = generator at hg
  exact generator_ne_one (hg.symm.trans (d.map_id (SingleObj.star PUnit.{1})))

private theorem counterexample : type_of% @OMA.S_mo_196354.main := by
  refine ⟨BC₂, Point, terminalMap BC₂, pairAction, pointAction, attach,
    toPointAction (freeOrbit Point), toPointAction pairAction, fun _ _ _ => Subsingleton.elim _ _,
    equivariantPushout, EmptyGroupoid, EmptyGroupoid, BC₂, Point, emptyFunctor _ _,
    emptyFunctor _ _, diagonal, 𝟙 Point, emptyFunctor _ _, emptyFunctor _ _,
    emptyFunctor _ _, terminalMap BC₂, freeFixed BC₂, freeFixed Point, pairFixed,
    pointFixed, emptyFunctor_unique _ _, emptyFunctor_unique _ _, emptyFunctor_unique _ _,
    terminalMap_unique _ _, fixedSquare_not_pushout⟩

end OMA.S_mo_196354

theorem OMA.solution : type_of% @OMA.S_mo_196354.main :=
  OMA.S_mo_196354.counterexample
