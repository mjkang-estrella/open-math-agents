import OMAStatements.S_arxiv_2307_15248

open Representation in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_15248.main := by
  classical
  intro p _ G _ _ _ V _ _ _ ρ hp hρ hf
  letI : ρ.IsIrreducible := hρ
  let J := IntertwiningMap ρ ρ
  let e : ℂ ≃+* J := RingEquiv.ofBijective (algebraMap ℂ J) IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  let f : Subgroup.center G →* J := {
    toFun := fun z => ⟨ρ z.val,fun g => by
      change ρ z.val * ρ g = ρ g * ρ z.val
      rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp z.property g)]⟩
    map_one' := by ext v; change ρ 1 v = v; simp
    map_mul' := by intro a b; ext v; change ρ (a.val*b.val) v = ρ a.val (ρ b.val v); simp }
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (hf (congrArg (fun x : J => x.toLinearMap) h))
  exact ⟨hp.center_nontrivial,isCyclic_of_injective_ringHom (e.symm.toMonoidHom.comp f) (e.symm.injective.comp inj)⟩
