import OMAStatements.S_mo_34741
import Mathlib

open Set TopologicalSpace

namespace OMA.X_mo_34741

private local instance branchingTopology : TopologicalSpace (Fin 3) where
  IsOpen s := 0 ∈ s → s = univ
  isOpen_univ := fun _ => rfl
  isOpen_inter s t hs ht h := by rw [hs h.1, ht h.2, inter_self]
  isOpen_sUnion S hS h := by
    obtain ⟨s, hs, h0⟩ := mem_sUnion.mp h
    apply eq_univ_of_forall
    intro x
    refine mem_sUnion.mpr ⟨s, hs, ?_⟩
    rw [hS s hs h0]
    exact mem_univ x

private def A : Opens (Fin 3) :=
  ⟨{1}, by change (0 : Fin 3) ∈ ({1} : Set (Fin 3)) → _; decide +kernel⟩

private def B : Opens (Fin 3) :=
  ⟨{2}, by change (0 : Fin 3) ∈ ({2} : Set (Fin 3)) → _; decide +kernel⟩

private theorem root_not_mem_compl (U : Opens (Fin 3)) (hU : ∃ a, a ∈ U) : 0 ∉ Uᶜ := by
  intro h
  have hfull : (Uᶜ : Opens (Fin 3)).carrier = univ := (Uᶜ).isOpen h
  obtain ⟨a, ha⟩ := hU
  have ha' : a ∈ Uᶜ := by
    change a ∈ (Uᶜ).carrier
    rw [hfull]
    exact mem_univ a
  have hbot : a ∈ (⊥ : Opens (Fin 3)) := (inf_compl_eq_bot (a := U)) ▸
    (show a ∈ U ⊓ Uᶜ from ⟨ha, ha'⟩)
  exact hbot

end OMA.X_mo_34741

open OMA.X_mo_34741 in
theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  letI : TopologicalSpace (Fin 3) := branchingTopology
  intro h
  have hab : A ⊓ B = ⊥ := by
    apply Opens.ext
    ext x
    change (x = 1 ∧ x = 2) ↔ False
    exact iff_false_intro (fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2))
  have htop : Aᶜ ⊔ Bᶜ = ⊤ := by simpa only [hab, compl_bot, top_himp] using h _ A B
  have hroot : (0 : Fin 3) ∈ Aᶜ ⊔ Bᶜ := htop ▸ (show (0 : Fin 3) ∈ (⊤ : Opens (Fin 3)) from trivial)
  exact (show (0 : Fin 3) ∈ Aᶜ ∨ (0 : Fin 3) ∈ Bᶜ from hroot).elim
    (root_not_mem_compl A ⟨1, rfl⟩) (root_not_mem_compl B ⟨2, rfl⟩)
