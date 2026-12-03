import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq hlt
  have hgeom := summable_geometric_of_lt_one hq hlt
  have hsucc : Summable (fun n : ℕ => q ^ (n + 1)) := by
    simpa only [pow_succ] using hgeom.mul_right q
  have hcomp (n : ℕ) : q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) :=
    pow_le_pow_of_le_one hq hlt.le (by nlinarith)
  have hs : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => pow_nonneg hq _) hcomp hsucc
  refine ⟨hs, (hs.tsum_le_tsum hcomp hsucc).trans_eq ?_⟩
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq hlt, mul_comm, div_eq_mul_inv]
