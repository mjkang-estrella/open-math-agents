import OMAStatements.S_mo_364432

open CategoryTheory CategoryTheory.Limits OMA.S_mo_364432

noncomputable section

private abbrev K := ModuleCat.of ℚ ℚ
private abbrev V := ModuleCat.of ℚ (ℕ → ℚ)
private abbrev single (n : ℤ) := HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) n
private abbrev U := (single 0).obj K

private theorem scalar_apply (f : ℚ →ₗ[ℚ] ℚ) (x : ℚ) : f x = x * f 1 := by
  simpa only [smul_eq_mul, mul_one] using f.map_smul x (1 : ℚ)

private def scalarDual : Module.Dual ℚ ℚ ≃ₗ[ℚ] ℚ where
  toFun f := f 1
  invFun a := a • LinearMap.id
  left_inv f := LinearMap.ext fun x => by
    change f 1 * x = f x
    exact (mul_comm _ _).trans (scalar_apply f x).symm
  right_inv a := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem unit_id_ne_zero : 𝟙 U ≠ 0 := by
  intro h
  let G := HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0
  let C := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj K
  let e : G.obj U ≅ K :=
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (.up ℤ) 0).app C ≪≫
      (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).app K
  have hg : 𝟙 (G.obj U) = 0 := by
    calc
      𝟙 (G.obj U) = G.map (𝟙 U) := (G.map_id U).symm
      _ = G.map 0 := congrArg G.map h
      _ = 0 := G.map_zero _ _
  have hk : 𝟙 K = 0 := by
    calc
      𝟙 K = e.inv ≫ 𝟙 (G.obj U) ≫ e.hom := by simp
      _ = 0 := by simp [hg]
  have hv := congrArg (fun f : K ⟶ K => f.hom (1 : ℚ)) hk
  norm_num at hv

private theorem shifted_unit_hom_zero {n : ℤ} (hn : n ≠ 0)
    (g : U ⟶ (shiftFunctor H n).obj U) : g = 0 := by
  let e : (shiftFunctor H n).obj U ≅ (single (-n)).obj K :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso n (-n) 0 (by omega)).app K
  have hne : (0 : ℤ) ≠ -n := by omega
  have hzero : (g ≫ e.hom).out = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) (-n) K 0 hne).eq_of_tgt _ _
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  let Q := HomotopyCategory.quotient (ModuleCat.{0} ℚ) (.up ℤ)
  have hmap : Q.map (g ≫ e.hom).out = g ≫ e.hom :=
    HomotopyCategory.quotient_map_out (g ≫ e.hom)
  have hz : Q.map (g ≫ e.hom).out = 0 := by rw [hzero, Functor.map_zero]
  exact hmap.symm.trans hz

private theorem scalar_endomorphism (f : U ⟶ U) :
    ∃ a : ℚ, f = a • 𝟙 U := by
  let G := CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0
  let g : K ⟶ K := G.preimage f.out
  have hg : (single 0).map g = f := by
    change (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (.up ℤ)).map (G.map g) = f
    rw [show G.map g = f.out from G.map_preimage _]
    exact HomotopyCategory.quotient_map_out f
  let a := g.hom 1
  refine ⟨a, ?_⟩
  have hscalar : g = a • 𝟙 K := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.hom x = a * x
    exact (scalar_apply g.hom x).trans (mul_comm _ _)
  calc
    f = (single 0).map g := hg.symm
    _ = (single 0).map (a • 𝟙 K) := congrArg (single 0).map hscalar
    _ = a • 𝟙 U := by
      rw [Functor.map_smul]
      exact congrArg (fun u : U ⟶ U => (a : ℚ) • u) ((single 0).map_id K)

private def intoHead : K ⟶ V := ModuleCat.ofHom
  { toFun := fun x n => Nat.casesOn n x (fun _ => 0)
    map_add' := fun x y => by funext n; cases n <;> simp
    map_smul' := fun a x => by funext n; cases n <;> simp }

private def head : V ⟶ K := ModuleCat.ofHom
  { toFun := fun x => x 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def pad : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x n => Nat.casesOn n 0 x
    map_add' := fun x y => by funext n; cases n <;> simp
    map_smul' := fun a x => by funext n; cases n <;> simp }

private def tail : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x n => x (n + 1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem head_split : intoHead ≫ head = 𝟙 K := rfl

private theorem shift_split : pad ≫ tail = 𝟙 V := rfl

private theorem head_commutator : head ≫ intoHead + tail ≫ pad = pad ≫ tail := by
  apply ModuleCat.hom_ext
  ext x n
  cases n <;> simp [head, intoHead, tail, pad]

private theorem cyclic_vanishes
    (tr : (X : H) → (X ⟶ X) → ℚ)
    (additive : ∀ (X : H) (f g : X ⟶ X), tr X (f + g) = tr X f + tr X g)
    (cyclic : ∀ (X Y : H) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)) :
    tr U (𝟙 U) = 0 := by
  let F := single 0
  have hhead : F.map intoHead ≫ F.map head = 𝟙 U := by
    rw [← F.map_comp, head_split, F.map_id]
  have hproj : F.map head ≫ F.map intoHead + F.map tail ≫ F.map pad =
      F.map pad ≫ F.map tail := by
    simpa only [Functor.map_add, Functor.map_comp] using congrArg F.map head_commutator
  rw [← hhead, cyclic]
  have hh := congrArg (tr (F.obj V)) hproj
  rw [additive, cyclic (F.obj V) (F.obj V) (F.map tail) (F.map pad)] at hh
  exact add_right_cancel (hh.trans (zero_add _).symm)

theorem OMA.solution : type_of% @OMA.S_mo_364432.main := by
  refine ⟨⟨scalarDual⟩, ?_⟩
  intro n h
  obtain ⟨tr, cyclic, nondegenerate⟩ := h
  obtain ⟨g, hg⟩ := nondegenerate U U (𝟙 U) unit_id_ne_zero
  by_cases hn : n = 0
  · subst n
    let e := shiftFunctorZero H ℤ
    let τ (X : H) (f : X ⟶ X) := tr X (f ≫ e.inv.app X)
    have ha (X : H) (f g : X ⟶ X) : τ X (f + g) = τ X f + τ X g := by
      simp only [τ, Preadditive.add_comp, map_add]
    have hc (X Y : H) (f : X ⟶ Y) (g : Y ⟶ X) : τ X (f ≫ g) = τ Y (g ≫ f) := by
      have he : f ≫ e.inv.app Y = e.inv.app X ≫ (shiftFunctor H (0 : ℤ)).map f :=
        e.inv.naturality f
      simpa only [τ, Category.assoc, he] using cyclic X Y f (g ≫ e.inv.app X)
    have hz := cyclic_vanishes τ ha hc
    obtain ⟨a, heq⟩ := scalar_endomorphism (g ≫ e.hom.app U)
    have hgg : g = (a • 𝟙 U) ≫ e.inv.app U := by
      rw [← heq]
      simp
    apply hg
    rw [Category.id_comp, hgg, Linear.smul_comp, map_smul]
    rw [show tr U ((𝟙 U) ≫ e.inv.app U) = 0 from hz, smul_zero]
  · rw [shifted_unit_hom_zero hn g, comp_zero, map_zero] at hg
    exact hg rfl
