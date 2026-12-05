import OMAStatements.S_mo_373147

open OMA.S_mo_373147

theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hodd
  obtain ⟨a, ha⟩ := hodd
  have hn : 0 < n := by omega
  constructor
  · let edge (i j : Fin n) : Fin n := ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
    have hmod (x : ℕ) (hx : x < 2 * n) : x % n = if x < n then x else x - n := by
      split
      · exact Nat.mod_eq_of_lt ‹x < n›
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hinj (i : Fin n) : Function.Injective (edge i) := by
      intro j k h
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      have he : (i.val + j.val) % n = (i.val + k.val) % n := congrArg Fin.val h
      rw [hmod _ (by omega), hmod _ (by omega)] at he
      apply Fin.ext
      split at he <;> split at he <;> omega
    refine ⟨fun i => edge i i, edge, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact Fin.ext (by simp only [edge, Nat.add_comm])
    · intro i j hne h
      have hi := i.isLt
      have hj := j.isLt
      have he : (i.val + i.val) % n = (j.val + j.val) % n := congrArg Fin.val h
      rw [hmod _ (by omega), hmod _ (by omega)] at he
      apply hne
      apply Fin.ext
      split at he <;> split at he <;> omega
    · intro i j hij he
      exact hij ((hinj i he).symm)
    · intro i j l _ _ hjl hl
      exact hjl (hinj i hl)
  · intro k hk
    obtain ⟨cv, _, _, hv, _, _⟩ := hk
    have hi : Function.Injective cv := fun _ _ h => Classical.byContradiction fun h' => hv _ _ h' h
    simpa using Fintype.card_le_of_injective cv hi
