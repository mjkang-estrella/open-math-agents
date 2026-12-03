import OMAStatements.S_mo_38035

open TensorProduct Coalgebra
open OMA.S_mo_38035

namespace OMA.X_mo_38035

noncomputable section

variable {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring A] [Algebra K A]

/-- Contract the right tensor factor against a linear functional. -/
private def contract {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap ∘ₗ f.lTensor V

private theorem contract_tmul {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (f : W →ₗ[K] K) (v : V) (w : W) :
    contract f (v ⊗ₜ[K] w) = f w • v := by
  simp [contract]

private theorem contract_rTensor {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (f : W →ₗ[K] K) (g : Module.End K V) (x : V ⊗[K] W) :
    contract f (g.rTensor W x) = g (contract f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [contract_tmul]
  | add x y hx hy => simp [hx, hy]

private abbrev DualRing (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] :=
  WithConv (Module.Dual K H)

private def atOne : DualRing K H →+* K where
  toFun f := f.ofConv 1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by simp
  map_mul' f g := by
    change (f * g) (1 : H) = f 1 * g 1
    simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def]

private theorem eval_contract (f g : Module.Dual K H) (x : H ⊗[K] H) :
    f (contract g x) = LinearMap.mul' K K (TensorProduct.map f g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [contract_tmul, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- Split evaluation at 1 as a map of left convolution modules to obtain an integral. -/
private theorem normalized_integral [IsSemisimpleRing (DualRing K H)] :
    ∃ η : Module.Dual K H, η 1 = 1 ∧ ∀ h : H, contract η (comul h) = η h • (1 : H) := by
  let ev : DualRing K H →+* K := atOne
  let I : Submodule (DualRing K H) (DualRing K H) := RingHom.ker ev
  obtain ⟨J, hJ⟩ := exists_isCompl I
  obtain ⟨a, t, ht, -⟩ := Submodule.existsUnique_add_of_isCompl hJ (1 : DualRing K H)
  have ha : ev a = 0 := a.property
  have ht1 : ev t = 1 := by
    have eq := congrArg ev ht
    simpa only [map_add, map_one, ha, zero_add] using eq
  have hm (f : DualRing K H) : f * t.val = algebraMap K (DualRing K H) (ev f) * t.val := by
    let g := algebraMap K (DualRing K H) (ev f)
    have hg : ev g = ev f := by
      change ((algebraMap K (DualRing K H) (ev f)) : DualRing K H) (1 : H) = ev f
      simp [LinearMap.convAlgebraMap_apply]
    have hI : f * t.val - g * t.val ∈ I := by
      change ev (f * t.val - g * t.val) = 0
      simp [hg]
    have hJ' : f * t.val - g * t.val ∈ J :=
      J.sub_mem (J.smul_mem f t.property) (J.smul_mem g t.property)
    have hz : f * t.val - g * t.val ∈ I ⊓ J := ⟨hI, hJ'⟩
    rw [hJ.inf_eq_bot, Submodule.mem_bot] at hz
    exact sub_eq_zero.mp hz
  refine ⟨t.val.ofConv, ht1, fun h => ?_⟩
  apply Module.eval_apply_injective K
  ext φ
  change φ (contract t.val.ofConv (comul h)) = φ (t.val.ofConv h • (1 : H))
  rw [eval_contract, ← LinearMap.convMul_apply (WithConv.toConv φ) t.val, hm,
    ← Algebra.smul_def]
  change φ 1 • t.val.ofConv h = φ (t.val.ofConv h • (1 : H))
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

private def embed : A →ₗ[K] DoubleSmash K H A :=
  ((TensorProduct.mk K (A ⊗[K] H) (Module.Dual K H)).flip (Coalgebra.counit (R := K))) ∘ₗ
    ((TensorProduct.mk K A H).flip 1)

private theorem embed_apply (a : A) :
    embed (K := K) (H := H) a = (a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] Coalgebra.counit (R := K) := rfl

private theorem left_first_commutes (η : Module.Dual K H) (a : A) (x : A ⊗[K] H) :
    contract η ((LinearMap.mulLeft K a).rTensor H x) = a * contract η x :=
  contract_rTensor η (LinearMap.mulLeft K a) x

private theorem right_first_commutes (ρ : H →ₐ[K] Module.End K A) (η : Module.Dual K H)
    (hη : ∀ h : H, contract η (comul h) = η h • (1 : H)) (b : A) (x : A ⊗[K] H) :
    contract η (rightOnFirstTwo ρ b x) = contract η x * b := by
  have he : contract η ∘ₗ rightOnFirstTwo ρ b = LinearMap.mulRight K b ∘ₗ contract η := by
    apply TensorProduct.ext'
    intro a h
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, contract_tmul]
    have hact (t : H ⊗[K] H) :
        contract η ((LinearMap.mul' K A).rTensor H
          ((TensorProduct.assoc K A A H).symm (a ⊗ₜ[K] (actAt ρ b).rTensor H t))) =
          a * actAt ρ b (contract η t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [contract_tmul]
      | add u v hu hv => simp [hu, hv, mul_add, tmul_add]
    simp only [rightOnFirstTwo, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe]
    rw [hact, hη h, map_smul, mul_smul_comm, smul_mul_assoc]
    have : actAt ρ b (1 : H) = b := by
      change ρ 1 b = b
      simp
    rw [this]
  exact LinearMap.congr_fun he x

end

end OMA.X_mo_38035

open OMA.X_mo_38035 in
theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  intro K H A _ _ _ _ _ _ _ _ _ _ ρ _
  obtain ⟨η, hη₁, hη⟩ := normalized_integral (K := K) (H := H)
  let ev : Module.Dual K H →ₗ[K] K := LinearMap.applyₗ (R := K) (1 : H)
  let p : DoubleSmash K H A →ₗ[K] A := contract η ∘ₗ contract ev
  refine ⟨embed, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [p, ev, embed_apply, contract_tmul, hη₁]
  · intro a b
    simp [embed_apply, leftAction]
  · intro a b
    simp [embed_apply, rightAction, rightOnFirstTwo, Algebra.TensorProduct.one_def, actAt]
  · intro a x
    change contract η (contract ev (leftAction a x)) = a * contract η (contract ev x)
    rw [leftAction, contract_rTensor, left_first_commutes]
  · intro a x
    change contract η (contract ev (rightAction ρ a x)) = contract η (contract ev x) * a
    rw [rightAction, contract_rTensor, right_first_commutes ρ η hη]
