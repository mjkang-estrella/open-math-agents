import OMAStatements.S_mo_297061

open OMA.S_mo_297061 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_297061.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      exact (Primrec.beq (α := ℕ)).to_comp.comp (hf.comp Computable.fst) Computable.snd
    · intro h
      have hp : ComputablePred (fun z : ℕ × ℕ => f z.1 = z.2) :=
        ComputablePred.computable_iff.2 ⟨_, h, funext (fun z => propext (by simp))⟩
      have ex (x : ℕ) : ∃ n, f x = n := ⟨_, rfl⟩
      exact (Computable.find (P := fun x n => f x = n) hp ex).of_eq
        (fun x => (Nat.find_spec (ex x)).symm)
  · intro x y
    simp only [oneBitGraph, beq_iff_eq]
    constructor
    · intro h
      simpa [h] using Nat.sum_map_two_pow_bitIndices y
    · rintro rfl
      exact Nat.bitIndices_two_pow x
  · intro c k
    let C := c * 2^k
    have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
    have hm := (tendsto_const_nhds (x := (C : ℝ))).mul ht
    have he : ∀ᶠ n : ℕ in atTop, (C : ℝ) * ((n : ℝ)^k / 2^n) < 1 :=
      hm.eventually_lt_const (by simp)
    obtain ⟨n, hn, hb⟩ := (he.and (eventually_ge_atTop 1)).exists
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
    have hn' : C * n^k < 2^n := by exact_mod_cast hn
    refine ⟨2^n, ?_⟩
    rw [Nat.size_pow, Nat.size_pow]
    have hb' : n+1 ≤ 2*n := by omega
    calc c * (n+1)^k ≤ c * (2*n)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' _)
         _ = C * n^k := by simp [C, mul_pow, mul_assoc]
         _ < 2^n + 1 := by omega
