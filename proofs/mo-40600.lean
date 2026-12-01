import OMAStatements.S_mo_40600

namespace OMA.X_mo_40600

/-- Up-sets as bit masks: bit `b` of `mask a` is set when `a ≤ b`. Hasse diagram:
0 < 2, 3; 2 < 4, 5; 3 < 5, 6; 4 < 7, 9; 5 < 7, 8; 6 < 8, 9; 7, 8, 9 < 1. -/
def mask : Fin 10 → ℕ := ![1023, 2, 950, 1002, 658, 418, 834, 130, 258, 514]

def cmask : Fin 10 → ℕ := ![12, 0, 48, 96, 640, 384, 768, 2, 2, 2]

def R (a b : Fin 10) : Bool := Nat.testBit (mask a) b

def cv (a b : Fin 10) : Bool := Nat.testBit (cmask a) b

def rk : Fin 10 → ℕ := ![0, 4, 1, 1, 2, 2, 2, 3, 3, 3]

set_option maxRecDepth 100000 in
lemma cov_iff : ∀ a b, OMA.S_mo_40600.Covers R a b ↔ cv a b = true := by decide

end OMA.X_mo_40600

open OMA.X_mo_40600 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨R, rk, by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · have h : ∀ a b, cv a b = true → rk b = rk a + 1 := by decide
    intro a b hab
    exact h a b ((cov_iff a b).mp hab)
  · have h : ∀ z x y : Fin 10, x ≠ y → cv z x = true → cv z y = true →
        ∃ w, cv x w = true ∧ cv y w = true := by decide
    intro z x y hxy h1 h2
    obtain ⟨w, hw1, hw2⟩ := h z x y hxy ((cov_iff _ _).mp h1) ((cov_iff _ _).mp h2)
    exact ⟨w, (cov_iff _ _).mpr hw1, (cov_iff _ _).mpr hw2⟩
  · have h : ∀ a b c d : Fin 10, a ≠ b → c ≠ d → cv a c = true → cv a d = true →
        cv b c = true → cv b d = false := by decide
    intro a b c d hab hcd h1 h2 h3 h4
    have := h a b c d hab hcd ((cov_iff _ _).mp h1) ((cov_iff _ _).mp h2) ((cov_iff _ _).mp h3)
    rw [(cov_iff _ _).mp h4] at this
    exact absurd this (by decide)
