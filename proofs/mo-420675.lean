import OMAStatements.S_mo_420675

/-!
Yes: the coinduced ring topology, the infimum (in the order where smaller means finer) of all
ring topologies on `S` for which `q` is continuous. A map into an infimum of topologies is
continuous exactly when it is continuous into each of them, so `q` is continuous for it, and it is
finer than every ring topology making `q` continuous. The epimorphism hypothesis is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420675.main := by
  intro R S _ _ t q _
  refine ⟨@RingTopology.coinduced R S t.toTopologicalSpace _ q,
    @RingTopology.coinduced_continuous R S t.toTopologicalSpace _ q, fun v hv => sInf_le ?_⟩
  exact continuous_iff_coinduced_le.1 hv
