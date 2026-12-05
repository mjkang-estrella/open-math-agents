import OMAStatements.S_mo_199128

namespace OMA.X_mo_199128

open OMA.S_mo_199128

/-- All two-element subsets of a four-point set: the lines of the affine plane of order 2. -/
def L : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2

theorem lin : IsLinearHypergraph L := by
  unfold IsLinearHypergraph L
  decide

theorem nbr_card : ∀ v : L,
    (Finset.univ.filter (fun w : L => v ≠ w ∧ ((v : Finset (Fin 4)) ∩ w).Nonempty)).card = 4 := by
  unfold L
  decide

theorem nbr_eq (v : L) : (assocGraph L).neighborSet v =
    ↑(Finset.univ.filter (fun w : L => v ≠ w ∧ ((v : Finset (Fin 4)) ∩ w).Nonempty)) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, assocGraph, SimpleGraph.fromRel_adj, Finset.coe_filter,
    Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.inter_comm (w : Finset (Fin 4)), or_self]

end OMA.X_mo_199128

open OMA.S_mo_199128 OMA.X_mo_199128 in
theorem OMA.solution : type_of% @OMA.S_mo_199128.main := by
  refine ⟨L, inferInstance, assocGraph L, ?_⟩
  have hl : linearIntersectionNumber (assocGraph L) ≤ 4 :=
    Nat.sInf_le ⟨by norm_num, L, lin, ⟨SimpleGraph.Iso.refl⟩⟩
  have hc : 4 ≤ sSup {d : ℕ | ∃ H : (assocGraph L).Subgraph, H.verts.Nonempty ∧
      ∀ v ∈ H.verts, d ≤ (H.neighborSet v).ncard} := by
    apply le_csSup
    · refine ⟨Nat.card L, ?_⟩
      rintro d ⟨H, ⟨v, hv⟩, hd⟩
      refine (hd v hv).trans ?_
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    · refine ⟨⊤, ⟨⟨_, Finset.mem_powersetCard.2 ⟨Finset.subset_univ ({0, 1} : Finset (Fin 4)),
        by decide⟩⟩, trivial⟩, ?_⟩
      intro v _
      have : (⊤ : (assocGraph L).Subgraph).neighborSet v = (assocGraph L).neighborSet v := by
        ext w; simp
      rw [this, nbr_eq, Set.ncard_coe_finset, nbr_card]
  unfold coloringNumber
  omega
