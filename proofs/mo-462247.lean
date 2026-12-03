import OMAStatements.S_mo_462247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have hn := Nat.choose_succ_right_eq (2*n+1) n
  have hm := Nat.choose_mul_succ_eq (2*n) n
  have hsub : 2*n+1-n = n+1 := by omega
  rw [hsub] at hn hm
  have he : (n+1) * Nat.choose (2*(n+1)) (n+1) =
      2*(2*n+1)*Nat.choose (2*n) n := calc
    _ = (Nat.choose (2*n+1) n + Nat.choose (2*n+1) (n+1)) * (n+1) := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.choose_succ_succ', Nat.mul_comm]
    _ = _ := by rw [Nat.add_mul, ← hm, hn, ← hm]; ring
  exact ⟨he, by
    have hh := congrArg (fun x : ℕ => x^2) he
    simpa only [mul_pow, show (2 : ℕ)^2 = 4 by decide] using hh⟩
