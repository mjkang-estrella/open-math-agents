import OMAStatements.S_mo_220169
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic

open OMA.S_mo_220169
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  have hkill (i j : Fin 3) : kill i (FreeGroup.of j) = if j = i then 1 else FreeGroup.of j := by
    simp [kill]
  have hN (i : Fin 3) : N i = (kill i).ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      simp [MonoidHom.mem_ker, hkill]
    · haveI : (N i).Normal := by unfold N; infer_instance
      let π : FreeGroup (Fin 3) →* FreeGroup (Fin 3) ⧸ N i := QuotientGroup.mk' (N i)
      have hπ : π (FreeGroup.of i) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
      have he : π.comp (kill i) = π := by
        apply FreeGroup.lift.symm.injective
        funext j
        change π (kill i (FreeGroup.of j)) = π (FreeGroup.of j)
        rw [hkill]
        split
        · rename_i h
          subst j
          simp [hπ]
        · rfl
      intro x hx
      have hh : π (kill i x) = π x := DFunLike.congr_fun he x
      rw [MonoidHom.mem_ker.mp hx, map_one] at hh
      exact (QuotientGroup.eq_one_iff _).mp hh.symm
  refine ⟨hN, ?_⟩
  intro u hu v hv w hw
  have h0 := MonoidHom.mem_ker.mp ((hN 0) ▸ hu)
  have h1 := MonoidHom.mem_ker.mp ((hN 1) ▸ hv)
  have h2 := MonoidHom.mem_ker.mp ((hN 2) ▸ hw)
  rw [hN 0, hN 1, hN 2]
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker, map_commutatorElement]
  simp [h0, h1, h2]
