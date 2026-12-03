import OMAStatements.S_mo_239190

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

namespace OMA.X_mo_239190

private theorem principal_iff {X A G : Type} [Group G] [MulAction Gᵐᵒᵖ X]
    [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X) (hp : 𝒢.Principal) :
    (semidirect G 𝒢).Principal ↔
      ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ := by
  constructor
  · intro h g hg γ he
    have hh : (γ,g) = (𝒢.unit (𝒢.r γ),1) := h (γ,g) he
    exact hg (congrArg Prod.snd hh)
  · intro h
    rintro ⟨γ,g⟩ he
    change 𝒢.r γ = MulOpposite.op g • 𝒢.s γ at he
    have hg : g = 1 := by
      by_contra hn
      exact h g hn γ he
    subst g
    simp only [MulOpposite.op_one,one_smul] at he
    exact Prod.ext (hp γ he) rfl

private theorem essentially {X A : Type} [TopologicalSpace X] (𝒢 : GroupoidData A X)
    (hp : 𝒢.Principal) : 𝒢.EssentiallyPrincipal := by
  intro F hF hI x hx
  apply subset_closure
  refine ⟨hx,?_⟩
  intro a hr hs
  rw [← hr]
  exact hp a (hr.trans hs.symm)

end OMA.X_mo_239190

open OMA.X_mo_239190

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · let G := Multiplicative ℤ
    let X := Gᵐᵒᵖ
    letI : TopologicalSpace X := ⊥
    letI : DiscreteTopology X := ⟨rfl⟩
    let ℋ : GroupoidData X X := ⟨id,id,id,fun x _ => x,id⟩
    have hf : FreeAction G X := by
      intro g x hx
      have he : MulOpposite.op g * x = (1 : X)*x := hx.trans (one_mul x).symm
      exact MulOpposite.op_injective (mul_right_cancel he)
    have hp : ℋ.Principal := fun _ _ => rfl
    have hs : (semidirect G ℋ).Principal := (principal_iff ℋ hp).mpr fun g hg x hx =>
      hg (hf g x hx.symm)
    refine ⟨X,X,G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      ℋ,inferInstance,?_,inferInstance,inferInstance,hp,hf,?_,hs,essentially _ hs⟩
    · refine ⟨?_,continuous_id,continuous_id,continuous_id,Topology.IsEmbedding.id,?_,?_⟩
      · simp [IsGroupoid,ℋ]
      · exact continuous_fst.continuousOn
      · exact Homeomorph.isLocalHomeomorph (Homeomorph.refl X)
    · intro g
      exact ⟨continuous_of_discreteTopology,continuous_of_discreteTopology,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro X A G _ _ _ _ _ ℋ hE hL hP hF hA
    exact principal_iff ℋ hP
