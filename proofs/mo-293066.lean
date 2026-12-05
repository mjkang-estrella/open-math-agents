import OMAStatements.S_mo_293066

open scoped TensorProduct
open TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_293066.main := by
  classical
  intro A B G _ _ _ _ _ _ _ fixed coord
  obtain ⟨n,x,y,hone,hother⟩ := coord
  let F : (B ⊗[A] B) →ₐ[B] (G → B) := AlgHom.pi (fun σ : G =>
    Algebra.TensorProduct.productLeftAlgHom (AlgHom.id B B) (MulSemiringAction.toAlgHom A B σ))
  have eval (b c : B) (σ : G) : F (b ⊗ₜ[A] c) σ=b*(σ • c) := rfl
  have kr (σ τ : G) : (∑ i,(σ • x i)*(τ • y i)) = if σ=τ then 1 else 0 := by
    by_cases h : σ=τ
    · subst τ
      simpa [Finset.smul_sum,smul_mul'] using congrArg (fun b : B => σ • b) hone
    · have H := congrArg (fun b : B => σ • b) (hother (σ⁻¹*τ) (fun he => h ((inv_mul_eq_one.mp he))))
      simpa [h,Finset.smul_sum,smul_mul',←mul_smul] using H
  let T (v : B) := ∑ σ : G,σ • v
  have fixedT (v : B) : ∃ a : A,algebraMap A B a=T v := by
    apply fixed
    intro τ
    simpa [T,Finset.smul_sum,←mul_smul] using Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : G => σ • v)
  have dual (c : B) : ∑ i,T (c*x i)*y i=c := by
    simp only [T,smul_mul',Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h (σ : G) : ∑ i,(σ • x i)*y i = if σ=1 then 1 else 0 := by simpa using kr σ 1
    simp [h,mul_ite]
  let inv (z : G → B) : B ⊗[A] B := ∑ i,(∑ σ : G,z σ*(σ • x i)) ⊗ₜ[A] y i
  have right (z : G → B) : F (inv z)=z := by
    funext τ
    simp only [inv,map_sum,Finset.sum_apply,eval,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,kr]
    simp [mul_ite]
  have left (u : B ⊗[A] B) : inv (F u)=u := by
    induction u using TensorProduct.induction_on with
    | zero => simp [inv]
    | add u v hu hv =>
      simp only [inv,map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_tmul] at *
      rw [hu,hv]
    | tmul b c =>
      have e (i : Fin n) : (∑ σ : G,F (b ⊗ₜ[A] c) σ*(σ • x i))=b*T (c*x i) := by
        simp [eval,T,smul_mul',Finset.mul_sum,mul_assoc]
      have slide (i : Fin n) : (b*T (c*x i)) ⊗ₜ[A] y i=b ⊗ₜ[A] (T (c*x i)*y i) := by
        obtain ⟨a,ha⟩ := fixedT (c*x i)
        rw [←ha,mul_comm b,←Algebra.smul_def,←Algebra.smul_def,TensorProduct.smul_tmul]
      simp only [inv,e,slide,←tmul_sum,dual]
  let iso := AlgEquiv.ofBijective F ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩
  exact ⟨⟨iso⟩,⟨(Units.mapEquiv iso.toMulEquiv).trans MulEquiv.piUnits⟩⟩
