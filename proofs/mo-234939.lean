import OMAStatements.S_mo_234939
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by exact_mod_cast (Nat.factorial_ne_zero N), ?_⟩
  intro H hfin hnot
  letI : H.FiniteIndex := hfin
  by_contra! hle
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero) hle
  apply hnot
  have hm := H.nsmul_index_mem (1 : ℤ)
  have hk' : (N.factorial : ℤ) = k • (H.index • (1 : ℤ)) := by
    simpa [nsmul_eq_mul, mul_comm] using (congrArg (fun n : ℕ => (n : ℤ)) hk)
  rw [hk']
  exact H.nsmul_mem hm k
