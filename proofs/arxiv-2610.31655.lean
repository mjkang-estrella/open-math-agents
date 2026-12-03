import OMAStatements.S_arxiv_2610_31655

open OMA.S_arxiv_2610_31655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hE hX hself
  have aux (j : ℕ) (hj : j ≤ m) (i : ℕ) (hi : i < m) :
      E i * numerator q X E j =
        (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    induction j with
    | zero => simp [numerator]
    | succ j ih =>
      have hj' : j < m := by omega
      let N := numerator q X E j
      have step (r : K) (ht : E i * (X j * E j) = r • ((X j * E j)*E i))
          (hn : E i*N = r • (N*E i)) :
          E i * (X j*E j - q⁻¹ • N) = r • ((X j*E j - q⁻¹ • N)*E i) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ht, hn, smul_sub, smul_smul]
        rw [mul_comm q⁻¹ r]
      have hstep (r : K) (hij : i ≠ j) (h : E i*E j = r • (E j*E i)) :
          E i * (X j * E j) = r • ((X j * E j)*E i) := by
        rw [← mul_assoc, hX i j hi hj' hij, mul_assoc, h, mul_smul_comm, mul_assoc]
      rw [numerator]
      rcases lt_trichotomy i j with hij|e|hji
      · rw [if_pos (by omega : i < j+1)]
        exact step q⁻¹ (hstep _ hij.ne (hE i j hij hj'))
          (by simpa [N, hij] using ih hj'.le)
      · subst i
        rw [if_pos (Nat.lt_succ_self j)]
        have hn : E j*N = q • (N*E j) := by simpa [N] using ih hj'.le
        rw [mul_sub, mul_smul_comm, hn, smul_smul, inv_mul_cancel₀ hq, one_smul]
        rw [← mul_assoc, hself j hj', add_mul, smul_mul_assoc, smul_mul_assoc,
          sub_mul, smul_mul_assoc, smul_sub, smul_smul, sub_smul, one_smul]
        abel
      · rw [if_neg (by omega : ¬ i < j+1)]
        have he : E i*E j = q • (E j*E i) := by
          rw [hE j i hji hi, smul_smul, mul_inv_cancel₀ hq, one_smul]
        exact step q (hstep _ hji.ne' he) (by simpa [N, lt_asymm hji] using ih hj'.le)
  intro i j hi hj
  simpa [Nat.lt_succ_iff] using aux (j+1) hj i hi
