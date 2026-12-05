import OMAStatements.S_mo_247822

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    have hcard : 1 < #S := lt_of_not_ge fun h => hS (Cardinal.le_one_iff_subsingleton.mp h)
    let f (n : ℕ) := #(X n)
    have hstep (n : ℕ) : f (n + 1) < f n := by
      obtain ⟨e⟩ := hX n
      have he : f n = #S ^ f (n + 1) := by
        simpa [f, Cardinal.mk_arrow] using e.cardinal_eq
      rw [he]
      exact Cardinal.cantor' _ hcard
    exact not_strictAnti_of_wellFoundedLT f (strictAnti_nat_of_succ_lt hstep)
  · intro hS
    letI : Subsingleton S := hS
    let X (n : ℕ) : Type _ := if n % 2 = 0 then PUnit else S
    refine ⟨X, fun n => ?_⟩
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp only [X, if_pos h, if_neg h']
      exact ⟨{ toFun := fun _ => id
               invFun := fun _ => PUnit.unit
               left_inv := fun _ => Subsingleton.elim _ _
               right_inv := fun _ => Subsingleton.elim _ _ }⟩
    · have h' : (n + 1) % 2 = 0 := by omega
      simp only [X, if_neg h, if_pos h']
      exact ⟨{ toFun := fun s _ => s
               invFun := fun f => f PUnit.unit
               left_inv := fun _ => rfl
               right_inv := fun f => funext fun x => by cases x; rfl }⟩
