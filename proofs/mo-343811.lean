import OMAStatements.S_mo_343811

import Mathlib
open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  constructor
  · intro G _
    constructor
    · intro h x y
      let H := Subgroup.normalClosure ({y} : Set G)
      have hy : y ∈ H := Subgroup.subset_normalClosure (by simp)
      have hcon : x*y*x⁻¹ ∈ H := (show H.Normal from Subgroup.normalClosure_normal).conj_mem y hy x
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (h y _ (H.mul_mem hcon (H.inv_mem hy)) _ hy)
    · intro h g
      have c (x : G) : x*g*x⁻¹*g = g*(x*g*x⁻¹) := by
        have s := commutatorElement_eq_one_iff_mul_comm.mp (h x g)
        simp only [commutatorElement_def] at s
        calc _ = (x*g*x⁻¹*g⁻¹*g)*g := by group
             _ = (g*(x*g*x⁻¹*g⁻¹))*g := congrArg (· * g) s
             _ = _ := by group
      haveI : IsMulCommutative (Subgroup.normalClosure ({g} : Set G)) := by
        apply Subgroup.isMulCommutative_closure
        intro a ha b hb
        simp only [Group.mem_conjugatesOfSet_iff,Set.mem_singleton_iff,exists_eq_left,isConj_iff] at ha hb
        obtain ⟨x,rfl⟩ := ha
        obtain ⟨y,rfl⟩ := hb
        have eq := congrArg (fun w => y*w*y⁻¹) (c (y⁻¹*x))
        calc
          _ = y*((y⁻¹*x)*g*(y⁻¹*x)⁻¹*g)*y⁻¹ := by group
          _ = _ := eq.trans (by group)
      exact fun a ha b hb => setLike_mul_comm ha hb
  · refine ⟨DihedralGroup 4,inferInstance,by decide,DihedralGroup.r 1,DihedralGroup.sr 0,by decide⟩
