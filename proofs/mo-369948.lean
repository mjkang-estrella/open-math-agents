import OMAStatements.S_mo_369948

open CategoryTheory CategoryTheory.Limits Opposite
namespace OMA.X_mo_369948
private theorem detect {A B : Type} [SmallCategory A] [Category.{0} B] (i : A ⥤ B)
    [i.op.IsDense] {b x : B} {f g : b ⟶ x}
    (h : ∀ a (k : x ⟶ i.obj a), f ≫ k = g ≫ k) : f = g := by
  apply Quiver.Hom.op_inj
  apply (i.op.denseAt (op x)).hom_ext'
  intro a k
  change 𝟙 _ ≫ k ≫ f.op = 𝟙 _ ≫ k ≫ g.op
  simpa using congrArg Quiver.Hom.op (h a.unop k.unop)
end OMA.X_mo_369948
open OMA.X_mo_369948
theorem OMA.solution : type_of% @OMA.S_mo_369948.main := by
  classical
  constructor
  · intro A B _ _ i _ _ b L α _
    let H := coyoneda.obj (op b)
    constructor
    · rintro ⟨e⟩
      let S (x : B) := {g : b ⟶ x // ∃ (a : A) (u : b ⟶ i.obj a) (v : i.obj a ⟶ x), u ≫ v = g}
      let F : B ⥤ Type := {
        obj := S
        map := fun {x y} k => ↾fun z => ⟨z.val ≫ k, by
          obtain ⟨a,u,v,h⟩ := z.property
          exact ⟨a,u,v ≫ k,by rw [← h,Category.assoc]⟩⟩
        map_id := by intro x; ext z; simp
        map_comp := by intro x y z f g; ext t; simp }
      let inc : F ⟶ H := {app := fun _ => ↾Subtype.val}
      let γ := α ≫ Functor.whiskerLeft i e.hom
      let δ : i ⋙ H ⟶ i ⋙ F := {
        app := fun a => ↾fun g => ⟨γ.app a g, ⟨a,γ.app a g,𝟙 _,Category.comp_id _⟩⟩
        naturality := by intro x y k; ext g; apply Subtype.ext; exact γ.naturality_apply k g }
      let d := L.descOfIsLeftKanExtension α F δ
      have he : d ≫ inc = e.hom := by
        apply L.hom_ext_of_isLeftKanExtension α
        ext a z
        exact congrArg Subtype.val (ConcreteCategory.congr_hom (L.descOfIsLeftKanExtension_fac_app α F δ a) z)
      let z := e.inv.app b (𝟙 b)
      obtain ⟨a,u,v,h⟩ := (d.app b z).property
      refine ⟨a,⟨⟨u,v,?_⟩⟩⟩
      calc u ≫ v = (d.app b z).val := h
           _ = (d ≫ inc).app b z := rfl
           _ = e.hom.app b z := by rw [he]
           _ = 𝟙 b := by simp [z]
    · rintro ⟨a,⟨s⟩⟩
      let β := L.descOfIsLeftKanExtension α H (𝟙 _)
      have fac (a') (v : b ⟶ i.obj a') : β.app _ (α.app a' v) = v :=
        ConcreteCategory.congr_hom (L.descOfIsLeftKanExtension_fac_app α H (𝟙 _) a') v
      let γ : H ⟶ L := {
        app := fun x => ↾fun y => L.map (s.r ≫ y) (α.app a s.i)
        naturality := by
          intro x y k
          ext z
          change L.map (s.r ≫ z ≫ k) (α.app a s.i) = L.map k (L.map (s.r ≫ z) (α.app a s.i))
          rw [← Category.assoc,Functor.map_comp_apply] }
      refine ⟨⟨β,γ,?_,?_⟩⟩
      · apply L.hom_ext_of_isLeftKanExtension α
        ext a' v
        change L.map (s.r ≫ β.app _ (α.app a' v)) (α.app a s.i) = α.app a' v
        rw [fac]
        have hn := α.naturality_apply (i.preimage (s.r ≫ v)) s.i
        simpa [Category.assoc,← Category.assoc s.i, s.retract] using hn.symm
      · ext x y
        change β.app x (L.map (s.r ≫ y) (α.app a s.i)) = y
        rw [β.naturality_apply,fac]
        change s.i ≫ s.r ≫ y = y
        rw [← Category.assoc,s.retract,Category.id_comp]
  · intro A B _ _ i _ _ _ b R α _
    let H := coyoneda.obj (op b)
    have make (x : B) (z : R.obj x) :
        ∃ g : b ⟶ x, ∀ a (k : x ⟶ i.obj a), g ≫ k = α.app a (R.map k z) := by
      let c : Cocone (CostructuredArrow.proj i.op (op x) ⋙ i.op) := {
        pt := op b
        ι := {
          app := fun a => (α.app a.left.unop (R.map a.hom.unop z)).op
          naturality := by
            intro a₁ a₂ f
            apply Quiver.Hom.unop_inj
            have hn := α.naturality_apply f.left.unop (R.map a₂.hom.unop z)
            have hw := congrArg Quiver.Hom.unop f.w
            dsimp at hw
            change (α.app a₂.left.unop (R.map a₂.hom.unop z) ≫ i.map f.left.unop) = _
            change _ = ((α.app a₁.left.unop (R.map a₁.hom.unop z)).op ≫ 𝟙 (op b)).unop
            rw [Category.comp_id]
            simpa [← Functor.map_comp_apply,hw] using hn.symm } }
      refine ⟨((i.op.denseAt (op x)).desc c).unop,?_⟩
      intro a k
      have h := (i.op.denseAt (op x)).fac c (CostructuredArrow.mk k.op)
      change (𝟙 _ ≫ k.op) ≫ (i.op.denseAt (op x)).desc c = (α.app a (R.map k z)).op at h
      rw [Category.id_comp] at h
      exact congrArg Quiver.Hom.unop h
    choose g hg using make
    let v : R ⟶ H := {
      app := fun x => ↾(g x)
      naturality := by
        intro x y f
        ext z
        apply detect i
        intro a k
        change g y (R.map f z) ≫ k = (g x z ≫ f) ≫ k
        rw [Category.assoc,hg,hg,Functor.map_comp_apply] }
    have va (a : A) (z : R.obj (i.obj a)) : v.app _ z = α.app a z := by
      simpa [v] using hg (i.obj a) z a (𝟙 _)
    let t := R.liftOfIsRightKanExtension α H (𝟙 _)
    have ht (a) (y : b ⟶ i.obj a) : α.app a (t.app _ y) = y :=
      ConcreteCategory.congr_hom (R.liftOfIsRightKanExtension_fac_app α H (𝟙 _) a) y
    refine ⟨⟨v,t,?_,?_⟩⟩
    · apply R.hom_ext_of_isRightKanExtension α
      ext a z
      change α.app _ (t.app _ (v.app _ z)) = α.app _ z
      rw [ht,va]
    · ext x y
      change g x (t.app _ y) = y
      apply detect i
      intro a k
      rw [hg,← t.naturality_apply,ht]
      rfl
