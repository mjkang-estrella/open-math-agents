import OMAStatements.S_mo_357764

open Set OMA.S_mo_357764
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  simp only [Set.mem_ofPred_eq, lt_sSup_iff, mem_iUnion, certifies]
  constructor
  · rintro ⟨_,⟨α,rfl,a,b,ha,hab,hb,hx,C,hC⟩,hr⟩
    exact ⟨a,b,⟨ha,hab,hb,α,C,hr,hC⟩,hx⟩
  · rintro ⟨a,b,⟨ha,hab,hb,α,C,hα,hC⟩,hx⟩
    exact ⟨α,⟨α,rfl,a,b,ha,hab,hb,hx,C,hC⟩,hα⟩
