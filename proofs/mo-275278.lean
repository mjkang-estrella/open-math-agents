import OMAStatements.S_mo_275278

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : type_of% @OMA.S_mo_275278.main := by
  let factors (n : ℕ) := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∣ n ∧ n ≠ 0)
  have hf (n : ℕ) : n.primeFactors = factors n := by
    ext p
    simp only [factors, Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1), h⟩, And.right⟩
  have hc : ∀ n : Fin 562,
      ((factors n.val).card = 3 ∧ Nat.Coprime n.val (Nat.totient n.val) ↔
        n.val = 255 ∨ n.val = 345 ∨ n.val = 435 ∨ n.val = 455 ∨ n.val = 561) := by
    unfold factors
    decide
  intro n hn
  rw [hf]
  exact and_comm.trans (hc ⟨n, Nat.lt_succ_of_le hn⟩)
