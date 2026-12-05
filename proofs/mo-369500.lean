import OMAStatements.S_mo_369500

namespace OMA.X_mo_369500
open OMA.S_mo_369500
noncomputable def transport {p : ℕ} {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    Elementary p G ≃ Elementary p H :=
  e.mapSubgroup.toEquiv.subtypeEquiv fun A => by
    change Nonempty (A ≃* _) ↔ Nonempty (A.map e.toMonoidHom ≃* _)
    exact ⟨fun h => h.map fun t => (e.subgroupMap A).symm.trans t,
      fun h => h.map fun t => (e.subgroupMap A).trans t⟩
noncomputable def inside {p : ℕ} {G : Type} [Group G] (H : Subgroup G) :
    Elementary p H ≃ {A : Elementary p G // A.1 ≤ H} where
  toFun A := ⟨⟨A.1.map H.subtype,A.2.map fun t =>
    (A.1.equivMapOfInjective H.subtype H.subtype_injective).symm.trans t⟩,Subgroup.map_subtype_le _⟩
  invFun A := ⟨A.1.1.subgroupOf H,A.1.2.map fun t => (Subgroup.subgroupOfEquivOfLe A.2).trans t⟩
  left_inv A := Subtype.ext (Subgroup.comap_map_eq_self_of_injective H.subtype_injective A.1)
  right_inv A := Subtype.ext (Subtype.ext (Subgroup.map_subgroupOf_eq_of_le A.2))
end OMA.X_mo_369500
open OMA.S_mo_369500 OMA.X_mo_369500 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_369500.main := by
  classical
  intro p _ G _ _ P
  letI := Fintype.ofFinite (Sylow p G)
  letI := Fintype.ofFinite (Elementary p G)
  have count {α : Type} [Fintype α] (f : α → Prop) [DecidablePred f] :
      Nat.card {x // f x} = ∑ x, if f x then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; simp
  have row (Q : Sylow p G) : Nat.card (Elementary p P) =
      ∑ A : Elementary p G, if A.1 ≤ Q.toSubgroup then 1 else 0 :=
    (Nat.card_congr ((transport (P.equiv Q)).trans (inside Q.toSubgroup))).trans (count _)
  calc
    _ = ∑ _Q : Sylow p G, Nat.card (Elementary p P) := by simp [Nat.card_eq_fintype_card]
    _ = ∑ Q : Sylow p G, ∑ A : Elementary p G, if A.1 ≤ Q.toSubgroup then 1 else 0 :=
      sum_congr rfl fun Q _ => row Q
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun A _ => (count _).symm
