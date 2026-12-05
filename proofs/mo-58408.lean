import OMAStatements.S_mo_58408

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro hs
    have ha := (hs a (Multiset.mem_cons_self a s)).2
    have hb := ih (fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq))
    obtain ⟨j, hj⟩ := ha
    rw [Multiset.sum_cons, Multiset.card_cons]
    omega
