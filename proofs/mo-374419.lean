import OMAStatements.S_mo_374419

open scoped TensorProduct

namespace OMA.X_mo_374419

private def homPi (A M N ι : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] :
    (ι → (M →ₗ[A] N)) ≃ₗ[A] (M →ₗ[A] (ι → N)) where
  toFun g := LinearMap.pi g
  invFun g i := (LinearMap.proj i).comp g
  left_inv _ := by
    funext i
    ext x
    rfl
  right_inv _ := by
    ext x i
    rfl
  map_add' _ _ := by
    ext x i
    rfl
  map_smul' _ _ := by
    ext x i
    rfl

end OMA.X_mo_374419

open OMA.X_mo_374419

theorem OMA.solution : type_of% @OMA.S_mo_374419.main := by
  classical
  intro A B F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let ι := Module.Free.ChooseBasisIndex B F
  let b : Module.Basis ι B F := Module.Free.chooseBasis B F
  let eG : F ⊗[B] (M →ₗ[A] N) ≃ₗ[B] (ι → (M →ₗ[A] N)) :=
    (TensorProduct.equivFinsuppOfBasisLeft b).trans (Finsupp.linearEquivFunOnFinite B _ ι)
  let eN : F ⊗[B] N ≃ₗ[B] (ι → N) :=
    (TensorProduct.equivFinsuppOfBasisLeft b).trans (Finsupp.linearEquivFunOnFinite B _ ι)
  refine ⟨(eG.restrictScalars A).trans ((homPi A M N ι).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl A M) (eN.symm.restrictScalars A))),?_⟩
  intro f g m
  change eN.symm (fun i => eG (f ⊗ₜ[B] g) i m) = f ⊗ₜ[B] (g m)
  apply eN.injective
  rw [eN.apply_symm_apply]
  funext i
  change (TensorProduct.equivFinsuppOfBasisLeft b (f ⊗ₜ[B] g)) i m =
    (TensorProduct.equivFinsuppOfBasisLeft b (f ⊗ₜ[B] (g m))) i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
  rfl
