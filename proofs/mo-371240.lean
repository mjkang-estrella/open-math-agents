import OMAStatements.S_mo_371240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P hP
  refine ⟨?_, ⟨∏ p ∈ P, p, rfl⟩⟩
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, y, hxy⟩ := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    obtain ⟨hpa, u, v, huv⟩ := hP a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpp := (hP p (Finset.mem_insert_of_mem hp)).1
      exact (Nat.coprime_primes hpa hpp).mpr (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hpa]
    have ha1 : ((a - 1 : ℕ) : ℤ) = u ^ 2 + v ^ 2 := by
      have := hpa.one_le
      push_cast [this]
      linarith
    refine ⟨u * x - v * y, u * y + v * x, ?_⟩
    push_cast [ha1]
    rw [hxy]
    ring
