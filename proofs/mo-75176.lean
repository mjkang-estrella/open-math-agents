import OMAStatements.S_mo_75176
import Mathlib

open Finset OMA.S_mo_75176

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  let w (a k : ℕ) := a.choose k * 2 ^ k
  have hsum (a : ℕ) : ∑ k ∈ range (a+1), w a k = 3 ^ a := by
    simpa [w,mul_comm] using (add_pow (2 : ℕ) 1 a).symm
  unfold hyper3F2
  rw [pow_add,← hsum m,← hsum n,sum_mul]
  let s := range (min m n + 1)
  have hsub : s ⊆ range (m+1) := range_mono (by omega)
  apply le_trans (b := ∑ k ∈ s, w m k * (∑ j ∈ range (n+1), w n j))
  · apply sum_le_sum
    intro k hk
    have hkn : k ∈ range (n+1) := by
      have hm := mem_range.mp hk
      exact mem_range.mpr (by omega)
    calc
      m.choose k * n.choose k * (2*k).choose k ≤
          m.choose k * n.choose k * 4^k :=
        Nat.mul_le_mul_left _ (Nat.centralBinom_le_four_pow k)
      _ = w m k * w n k := by simp only [w,show (4 : ℕ) = 2*2 by decide,mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) hkn)
  · exact sum_le_sum_of_subset hsub
