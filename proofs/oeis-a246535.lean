import OMAStatements.S_oeis_a246535

namespace OMA.X_oeis_a246535

open OMA.S_oeis_a246535

lemma finite_test (n m : ℕ) :
    Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → distinct b m ≤ n := by
  refine ⟨fun h b hb _ => h b hb, fun h b hb => ?_⟩
  by_cases hb' : b ^ n ≤ m
  · exact h b hb hb'
  · exact (List.toFinset_card_le _).trans ((Nat.digits_length_le_iff hb m).2 (by omega))

lemma good_example : Good 6 2610787117 := by
  refine (finite_test _ _).2 fun b hb hpow => ?_
  have hbound : b < 38 := by
    by_contra! h
    have hp : 38 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left h 6
    omega
  exact (by decide : ∀ b : Fin 38, 2 ≤ b.val → distinct b.val 2610787117 ≤ 6) ⟨b, hbound⟩ hb

lemma bad_example : ¬ Good 6 2610787118 := by
  intro h
  have hb : ∃ b : Fin 38, 2 ≤ b.val ∧ 6 < distinct b.val 2610787118 := by decide
  obtain ⟨b, h₂, h₆⟩ := hb
  exact (not_lt_of_ge (h b.val h₂)) h₆

end OMA.X_oeis_a246535

open OMA.X_oeis_a246535 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  exact ⟨fun n m _ => finite_test n m, good_example, bad_example, by decide, by decide⟩
