import OMAStatements.S_mo_268602

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.MonoidalClosed OMA.S_mo_268602

theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C D _ _ _ _ _ _ F _ _ hsep hlift X Y
  have hcompare (p : 𝟙_ C ⟶ (ihom X).obj Y) :
      uncurry' ((ε F ≫ F.map p) ≫ comparison F X Y) = F.map (uncurry' p) := by
    unfold comparison uncurry'
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_comp, uncurry_eq]
    simp only [Category.assoc, Functor.map_comp]
    rw [μ_natural_right_assoc F X p, right_unitality_inv_assoc]
  constructor
  intro Z f g hfg
  apply hsep f g
  intro A hA q
  cases hA
  obtain ⟨p, hp⟩ := hlift ((ihom X).obj Y) (q ≫ f)
  obtain ⟨r, hr⟩ := hlift ((ihom X).obj Y) (q ≫ g)
  change ε F ≫ F.map p = q ≫ f at hp
  change ε F ≫ F.map r = q ≫ g at hr
  have he : (ε F ≫ F.map p) ≫ comparison F X Y =
      (ε F ≫ F.map r) ≫ comparison F X Y := by
    rw [hp, hr, Category.assoc, Category.assoc, hfg]
  have hu := congrArg uncurry' he
  rw [hcompare, hcompare] at hu
  have hpr : p = r := by
    have hh := congrArg curry' (F.map_injective hu)
    simpa using hh
  rw [← hp, ← hr, hpr]
