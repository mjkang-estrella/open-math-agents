import OMAStatements.S_mo_508621
import Mathlib

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hmax h₂ h₅ h₁₃
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hlim : (∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔
      ∃ x : Fin 23, ∃ y : Fin 3, p = x.val ^ 2 + 65 * y.val ^ 2 := by
    constructor
    · rintro ⟨x,y,h⟩
      have hx : x < 23 := by
        by_contra! he
        have hh : 23 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left he 2
        omega
      have hy : y < 3 := by
        by_contra! he
        have hh : 3 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left he 2
        omega
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,h⟩
    · rintro ⟨x,y,h⟩
      exact ⟨x.val,y.val,h⟩
  rw [hlim]
  change (∃ x : Fin 23, ∃ y : Fin 3, p = x.val ^ 2 + 65 * y.val ^ 2) ↔
    ((∃ a : ZMod p, (5 : ZMod p) = a * a) ∧
      (∃ b : ZMod p, (13 : ZMod p) = b * b) ∧
      ∃ s : ZMod p, s ^ 2 = -1 ∧ ∃ t : ZMod p, -7 + 4 * s = t * t)
  have hlo := hp.two_le
  interval_cases p <;> first | contradiction | norm_num at hp <;> contradiction | decide
