import OMAStatements.S_mo_419873

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace OMA.X_mo_419873

universe u v w u' v'

noncomputable def phi {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    (F : C ⥤ FintypeCat.{w}) (G : D ⥤ FintypeCat.{w}) (e : C ≌ D) (i : e.functor ⋙ G ≅ F) :
    Aut G ≃* Aut F :=
  (e.symm.congrLeft.fullyFaithfulFunctor.autMulEquivOfFullyFaithful G).trans i.conjAut

lemma phi_app {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    (F : C ⥤ FintypeCat.{w}) (G : D ⥤ FintypeCat.{w}) (e : C ≌ D) (i : e.functor ⋙ G ≅ F)
    (σ : Aut G) (X : C) :
    autEmbedding F (phi F G e i σ) X = (i.app X).conjAut (autEmbedding G σ (e.functor.obj X)) := by
  apply Iso.ext
  show (i.conj (e.symm.congrLeft.fullyFaithfulFunctor.autMulEquivOfFullyFaithful G σ).hom).app X =
    (i.app X).conj (σ.hom.app (e.functor.obj X))
  rw [Iso.conj_apply]
  erw [Iso.conj_apply]
  simp [Equivalence.congrLeft]
  rfl

lemma phi_cont {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    (F : C ⥤ FintypeCat.{w}) (G : D ⥤ FintypeCat.{w}) (e : C ≌ D) (i : e.functor ⋙ G ≅ F) :
    Continuous (phi F G e i) := by
  rw [(autEmbedding_isClosedEmbedding F).isInducing.continuous_iff, continuous_pi_iff]
  intro X
  have : (fun σ => autEmbedding F (phi F G e i σ) X) =
      (fun τ => (i.app X).conjAut τ) ∘ (fun σ => autEmbedding G σ (e.functor.obj X)) := by
    funext σ
    exact phi_app F G e i σ X
  show Continuous (fun σ => autEmbedding F (phi F G e i σ) X)
  rw [this]
  exact continuous_of_discreteTopology.comp ((continuous_apply _).comp continuous_induced_dom)

end OMA.X_mo_419873

open OMA.X_mo_419873 in
theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  refine ⟨?_, ProfiniteGrp.isIso_toLimit _⟩
  intro C D _ _ _ _ F G _ _ e i
  exact ⟨{ phi F G e i with
    continuous_toFun := phi_cont F G e i
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (phi F G e i).toEquiv) (phi_cont F G e i) }⟩
