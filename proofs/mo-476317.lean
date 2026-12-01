import OMAStatements.S_mo_476317

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _
  dsimp only
  let d : 𝟙_ C ⟶ D := (η_ U D) ≫ (i ▷ D) ≫ (λ_ D).hom
  let h := (λ_ X).inv ≫ (d ▷ X)
  change ∃ e : ((kernel d) ⊗ X) ≅ kernel h,
      e.hom ≫ kernel.ι h = ((kernel.ι d) ▷ X) ≫ (λ_ X).hom
  let F := tensorRight X
  let : F.IsRightAdjoint := ⟨_, ⟨tensorRightAdjunction (HasLeftDual.leftDual X) X⟩⟩
  let e₁ := PreservesKernel.iso F d
  let e₂ := kernel.mapIso (F.map d) h (λ_ X) (Iso.refl _) (by
    change (d ▷ X) ≫ 𝟙 _ = (λ_ X).hom ≫ (λ_ X).inv ≫ (d ▷ X)
    simp)
  refine ⟨e₁ ≪≫ e₂, ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  have h₁ : e₁.hom ≫ kernel.ι (F.map d) = F.map (kernel.ι d) := by
    simp only [e₁, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have h₂ : e₂.hom ≫ kernel.ι h = kernel.ι (F.map d) ≫ (λ_ X).hom := by
    simp [e₂]
  rw [h₂, ← Category.assoc, h₁]
  rfl
