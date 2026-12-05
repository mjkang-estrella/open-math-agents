import OMAStatements.S_mo_199057

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ hN hF
  let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  haveI : IsNoetherianRing B := hN
  haveI : Module.FaithfullyFlat A B := hF
  have hNB : IsNoetherian B (B ⊗[A] A) :=
    isNoetherian_of_linearEquiv (TensorProduct.AlgebraTensorModule.rid A B B).symm
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat hNB
