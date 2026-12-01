import OMAStatements.S_mo_285676

namespace OMA.X_mo_285676

open OMA.S_mo_285676

theorem fd {n : ℕ} (A : Spinors n →ₗ[ℂ] Spinors n) (f : Base n → Spinors n)
    (hf : Differentiable ℝ f) (q : Base n ≃ₗᵢ[ℝ] Base n) (x v : Base n) :
    fderiv ℝ (fun y => A (f (q.symm y))) x v = A (fderiv ℝ f (q.symm x) (q.symm v)) := by
  let A' : Spinors n →L[ℝ] Spinors n := (A.restrictScalars ℝ).toContinuousLinearMap
  have h1 : HasFDerivAt (fun y => q.symm y) (q.symm.toContinuousLinearEquiv : Base n →L[ℝ] Base n) x :=
    q.symm.toContinuousLinearEquiv.hasFDerivAt
  have h2 := (hf (q.symm x)).hasFDerivAt.comp x h1
  have h3 := A'.hasFDerivAt.comp x h2
  have e : (fun y => A (f (q.symm y))) = A' ∘ (f ∘ fun y => q.symm y) := rfl
  rw [e, h3.fderiv]
  rfl

theorem coord (n : ℕ) (q : Base n ≃ₗᵢ[ℝ] Base n) (j k : Fin n) :
    (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) k = (q (EuclideanSpace.basisFun (Fin n) ℝ k)) j := by
  have h1 : (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) k =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have h2 : (q (EuclideanSpace.basisFun (Fin n) ℝ k)) j =
      inner ℝ (q (EuclideanSpace.basisFun (Fin n) ℝ k)) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  rw [h1, h2, LinearIsometryEquiv.inner_map_eq_flip]

theorem orth (n : ℕ) (q : Base n ≃ₗᵢ[ℝ] Base n) (k l : Fin n) :
    ∑ j, (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) k *
      (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) l = if k = l then 1 else 0 := by
  simp only [coord]
  have : ∑ j, (q (EuclideanSpace.basisFun (Fin n) ℝ k)) j * (q (EuclideanSpace.basisFun (Fin n) ℝ l)) j =
      inner ℝ (q (EuclideanSpace.basisFun (Fin n) ℝ k)) (q (EuclideanSpace.basisFun (Fin n) ℝ l)) := by
    rw [PiLp.inner_apply]
    simp [mul_comm]
  rw [this, LinearIsometryEquiv.inner_map_map]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, Pi.single_apply, eq_comm]

theorem sum_rot {n : ℕ} {S : Type*} [AddCommGroup S] [Module ℝ S]
    (B : Base n →ₗ[ℝ] Base n →ₗ[ℝ] S) (q : Base n ≃ₗᵢ[ℝ] Base n) :
    ∑ j, B (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      ∑ j, B (EuclideanSpace.basisFun (Fin n) ℝ j) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he
  have exp : ∀ u : Base n, B u u = ∑ k, ∑ l, (u k * u l) • B (e k) (e l) := by
    intro u
    have hu : u = ∑ k, u k • e k := by
      conv_lhs => rw [← e.toBasis.sum_repr u]
      simp [e]
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  rw [Finset.sum_congr rfl (fun j _ => exp (q.symm (e j))),
    Finset.sum_congr rfl (fun j _ => exp (e j))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have ho := orth n q k
  rw [← he] at ho
  simp only [ho]
  rw [Finset.sum_eq_single k]
  · simp only [if_true, one_smul]
    exact exp (e k)
  · intro l _ hl; simp [Ne.symm hl]
  · simp

end OMA.X_mo_285676

open OMA.X_mo_285676 in
theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  intro n ρ g q hq f hf x
  unfold OMA.S_mo_285676.dirac
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  set G := (g : CliffordAlgebra (OMA.S_mo_285676.euclideanQuadratic n)) with hG
  set Df := fderiv ℝ f (q.symm x) with hDf
  set ι := CliffordAlgebra.ι (OMA.S_mo_285676.euclideanQuadratic n) with hι
  have term : ∀ j : Fin n,
      ρ (ι (EuclideanSpace.basisFun (Fin n) ℝ j))
        (fderiv ℝ (fun y => ρ G (f (q.symm y))) x (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      ρ G (ρ (ι (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))
        (Df (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))) := by
    intro j
    rw [fd (ρ G) f hd q x]
    have h := hq (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply]
  rw [Finset.sum_congr rfl (fun j _ => term j), ← map_sum]
  congr 1
  let B : OMA.S_mo_285676.Base n →ₗ[ℝ] OMA.S_mo_285676.Base n →ₗ[ℝ] OMA.S_mo_285676.Spinors n :=
    LinearMap.mk₂ ℝ (fun a b => ρ (ι a) (Df b))
      (fun a a' b => by simp only [map_add, LinearMap.add_apply])
      (fun c a b => by
        simp only [map_smul]
        rw [← algebraMap_smul ℂ c (ρ (ι a)), LinearMap.smul_apply, algebraMap_smul])
      (fun a b b' => by simp only [map_add])
      (fun c a b => by
        simp only [map_smul]
        exact LinearMap.map_smul_of_tower (ρ (ι a)) c (Df b))
  exact sum_rot B q
