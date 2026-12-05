import OMAStatements.S_mo_503764

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_503764.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ p).1
  push_cast
  have hs : (∑ k ∈ Ico 1 p, (k : ZMod p) ^ (p - 1)) = ∑ _k ∈ Ico 1 p, (1 : ZMod p) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Ico.1 hk
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    have hd := (ZMod.natCast_eq_zero_iff k p).1 h
    exact (not_le_of_gt hk₂) (Nat.le_of_dvd (by omega) hd)
  rw [hs, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  simp
