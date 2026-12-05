import OMAStatements.S_mo_424303

open OMA.S_mo_424303

theorem OMA.solution : type_of% @OMA.S_mo_424303.main := by
  intro n m f b
  let L := (List.ofFn fun (i : Fin (2 ^ m)) => (finFunctionFinEquiv (m := 2) (n := m)).symm i)
    |>.map (fun w j => w j != 0)
  let clause (w : Assignment m) : Clause m := List.ofFn fun j => (j, !w j)
  have hall (w : Assignment m) : w ∈ L := by
    let code : Fin m → Fin 2 := fun j => if w j then 1 else 0
    apply List.mem_map.mpr
    refine ⟨code, List.mem_ofFn.mpr ⟨finFunctionFinEquiv code, Equiv.symm_apply_apply _ _⟩, ?_⟩
    funext j
    cases hj : w j <;> simp [code, hj]
  have hclause (w : Assignment m) : satisfiesClause b (clause w) ↔ b ≠ w := by
    constructor
    · rintro ⟨l, hl, he⟩ heq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      rw [heq] at he
      cases w j <;> simp at he
    · intro h
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ w j := by
        by_contra! hz
        exact h (funext hz)
      refine ⟨(j, !w j), List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
      cases hb : b j <;> cases hw : w j <;> simp_all
  constructor
  · intro h hf
    have hm : clause b ∈ impossibleOutputs f := by
      apply List.mem_map.mpr
      exact ⟨b, List.mem_filter.mpr ⟨hall b, decide_eq_true hf⟩, rfl⟩
    exact (hclause b).mp (h _ hm) rfl
  · intro h c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    apply (hclause w).mpr
    rintro rfl
    exact h (of_decide_eq_true (List.mem_filter.mp hw).2)
