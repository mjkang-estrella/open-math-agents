import OMAStatements.S_mo_398253
import Mathlib

open Module Submodule Set

theorem OMA.solution : type_of% @OMA.S_mo_398253.main := by
  intro F _ V _ _ _ k α ha hdim
  obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
    by_contra! h
    have hzero := (finrank_zero_iff_forall_zero (K := F)).2 h
    omega
  let T : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun i ↦ α i x)
  have hTx : x ∈ T.ker := by
    change T x = 0
    funext i
    exact ha i x
  have hk : Module.finrank F (Fin k → F) = k := by simp
  have hr : Module.finrank F T.range ≤ k := by
    exact (Submodule.finrank_le T.range).trans_eq hk
  have hl := T.finrank_range_add_finrank_ker
  have hker : 1 < Module.finrank F T.ker := by omega
  let a : T.ker := ⟨x, hTx⟩
  have hne : a ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hker hne
  let v : Fin 2 → V := ![x, (y : V)]
  have hv : LinearIndependent F v := by
    have hi := hy.map' T.ker.subtype (by simp)
    have he : T.ker.subtype ∘ ![a, y] = v := by funext j; fin_cases j <;> rfl
    rwa [he] at hi
  let W := span F (Set.range v)
  have hxy (i : Fin k) : α i x y = 0 := congrFun (LinearMap.mem_ker.1 y.property) i
  have hyx (i : Fin k) : α i y x = 0 := by
    have he := ha i (x + y)
    simpa [map_add, LinearMap.add_apply, ha, hxy] using he
  have hbb (i : Fin k) (j l : Fin 2) : α i (v j) (v l) = 0 := by
    fin_cases j <;> fin_cases l <;> simp [v, ha, hxy, hyx]
  refine ⟨W, by simp [W, finrank_span_eq_card hv], fun i u hu w hw ↦ ?_⟩
  have hsub (j : Fin 2) : W ≤ LinearMap.ker (α i (v j)) :=
    span_le.2 (Set.range_subset_iff.2 fun l ↦ LinearMap.mem_ker.2 (hbb i j l))
  have hflip : W ≤ LinearMap.ker ((α i).flip w) :=
    span_le.2 (Set.range_subset_iff.2 fun j ↦ hsub j hw)
  exact hflip hu
