import OMAStatements.S_mo_484956

open OMA.S_mo_484956 TensorProduct
namespace OMA.X484956
abbrev K := RatFunc ℂ
abbrev V := K × K
noncomputable def detB (x y : V) : K := x.1*y.2-x.2*y.1
noncomputable def G : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∀ x y,detB (g x) (g y)=detB x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} h x y := by simpa using (h (g.symm x) (g.symm y)).symm
noncomputable def shear (a : K) : G := ⟨{
  toFun := fun x => (x.1+a*x.2,x.2)
  invFun := fun x => (x.1-a*x.2,x.2)
  left_inv := fun x => by ext <;> simp
  right_inv := fun x => by ext <;> simp
  map_add' := fun x y => by ext <;> simp <;> ring
  map_smul' := fun s x => by ext <;> simp [mul_add,smul_eq_mul] <;> ring
  }, by intro x y; change (x.1+a*x.2)*y.2-x.2*(y.1+a*y.2)=_; dsimp [detB]; ring⟩
noncomputable def rot : G := ⟨{
  toFun := fun x => (-x.2,x.1)
  invFun := fun x => (x.2,-x.1)
  left_inv := fun x => by ext <;> simp
  right_inv := fun x => by ext <;> simp
  map_add' := fun x y => by ext <;> simp [add_comm]
  map_smul' := fun s x => by ext <;> simp
  }, by intro x y; change (-x.2)*y.1-x.1*(-y.2)=_; dsimp [detB]; ring⟩
noncomputable def ρ : G →* Module.End ℂ V where
  toFun g := g.val.toLinearMap.restrictScalars ℂ
  map_one' := rfl
  map_mul' _ _ := rfl
noncomputable def π := MonoidAlgebra.lift ℂ (Module.End ℂ V) G ρ
theorem irr : IsIrreducibleRep π := by
  refine ⟨inferInstance,?_⟩
  intro W h
  by_cases bot : W=⊥
  · exact Or.inl bot
  right
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have act (g : G) {x : V} (hx : x∈W) : g.val x∈W := by
    have h' := h (MonoidAlgebra.of ℂ G g) x hx
    change ρ g x∈W
    rwa [show π (MonoidAlgebra.of ℂ G g)=ρ g from MonoidAlgebra.lift_of _ _] at h'
  have existsY : ∃ z∈W,z.2≠0 := by
    by_cases hy : v.2=0
    · exact ⟨rot.val v,act rot hv,fun x => ne (Prod.ext x hy)⟩
    · exact ⟨v,hv,hy⟩
  obtain ⟨z,hz,hy⟩ := existsY
  have axis (a : K) : (a,0)∈W := by
    have hh := W.sub_mem (act (shear (a/z.2)) hz) hz
    convert hh using 1
    change (a,0)=(z.1+a/z.2*z.2-z.1,z.2-z.2)
    simp [div_mul_cancel₀ _ hy]
  apply top_unique
  intro x _
  exact (show (x.1,0)+rot.val (x.2,0)=x by ext <;> simp [rot]).symm ▸ W.add_mem (axis x.1) (act rot (axis x.2))
noncomputable def B (l : K →ₗ[ℂ] ℂ) : V ⊗[ℂ] V →ₗ[ℂ] ℂ :=
  l.comp (TensorProduct.lift (LinearMap.mk₂ ℂ detB
    (by intros; dsimp [detB]; ring)
    (by intros; dsimp [detB]; simp [Algebra.smul_def]; ring)
    (by intros; dsimp [detB]; ring)
    (by intros; dsimp [detB]; simp [Algebra.smul_def]; ring)))
theorem invariant (l : K →ₗ[ℂ] ℂ) : IsHopfInvariant π (B l) := by
  intro ξ x y
  induction ξ using MonoidAlgebra.induction_on with
  | of g =>
    have hh := MonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) g
    change B l (actTensor π (Coalgebra.comul (MonoidAlgebra.single g (1:ℂ))) (x ⊗ₜ[ℂ] y))=_
    rw [hh.comul_eq_tmul_self]
    change l (detB (π (MonoidAlgebra.single g 1) x) (π (MonoidAlgebra.single g 1) y))=_
    simp [π,MonoidAlgebra.lift_single,ρ,show detB (g.val x) (g.val y)=detB x y from g.property x y,B,MonoidAlgebra.of]
    exact congrArg l (g.property x y)
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,add_mul]
  | smul c a ha => simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,ha,mul_assoc]
end OMA.X484956
open OMA.X484956
theorem OMA.solution : type_of% @OMA.S_mo_484956.main := by
  classical
  intro claim
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (V := K) (show (1:K)≠0 from one_ne_zero)
  let t : K := RatFunc.X
  let l' := l.comp ((LinearMap.mulLeft ℂ t) : K →ₗ[ℂ] K)
  have eval (m : K →ₗ[ℂ] ℂ) (z : K) : B m (((z,0):V) ⊗ₜ[ℂ] ((0,1):V))=m z := by simp [B,detB]
  have ne : B l≠0 := by
    intro h
    have hh := eval l 1
    rw [h,LinearMap.zero_apply,hl] at hh
    exact zero_ne_one hh
  obtain ⟨c,hc⟩ := claim (MonoidAlgebra ℂ G) V π irr (B l) (B l') (invariant l) (invariant l') ne
  have eq (z : K) : l (t*z)=c*l z := by
    have he := congrArg (fun b : V ⊗[ℂ] V →ₗ[ℂ] ℂ => b (((z,0):V) ⊗ₜ[ℂ] ((0,1):V))) hc
    change l' z=c*l z
    simpa only [LinearMap.smul_apply,smul_eq_mul,eval] using he
  have nt : t-algebraMap ℂ K c≠0 := by
    intro e
    apply RatFunc.transcendental_X (K := ℂ)
    change IsAlgebraic ℂ t
    rw [sub_eq_zero.mp e]; exact isAlgebraic_algebraMap c
  let z := (t-algebraMap ℂ K c)⁻¹
  have one : t*z-c • z=1 := by rw [Algebra.smul_def,← sub_mul]; exact mul_inv_cancel₀ nt
  have h := congrArg l one
  rw [map_sub,map_smul,eq,smul_eq_mul,sub_self,hl] at h
  exact zero_ne_one h
