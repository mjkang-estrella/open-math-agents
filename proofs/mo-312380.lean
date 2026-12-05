import OMAStatements.S_mo_312380
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_312380.main := by
  refine ⟨fun n k S hn hS hk hint => ?_, ?_⟩
  · have hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A.offDiag B.offDiag := by
      intro A hA B hB hAB
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_offDiag] at h1 h2
      have hsub : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [h1, h2]
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_pair h1.2.2] at h3
      have := hint A hA B hB hAB
      omega
    have hsub : S.biUnion (fun A => A.offDiag) ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_offDiag] at hp ⊢
      obtain ⟨A, _, _, _, h⟩ := hp
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
    have hsum : ∑ A ∈ S, A.offDiag.card = n * (k * k - k) := by
      rw [Finset.sum_congr rfl (fun A hA => by rw [Finset.offDiag_card, hk A hA]),
        Finset.sum_const, hS, smul_eq_mul]
    rw [hsum] at h
    have h2 : n * (k * (k - 1)) ≤ n * (n - 1) := by
      rw [Nat.mul_sub_one, Nat.mul_sub_one]; exact h
    exact Nat.le_of_mul_le_mul_left h2 hn
  · refine ⟨{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}, ?_⟩
    decide
