import OMAStatements.S_arxiv_2310_20600

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  have h2 : (2 : ℚ) ^ S.card = ∏ _i ∈ S, (2 : ℚ) := by rw [Finset.prod_const]
  have h3 : (3 / 2 : ℚ) ^ S.card = ∏ _i ∈ S, (3 / 2 : ℚ) := by rw [Finset.prod_const]
  rw [h2, h3, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ge_iff_le]
  apply Finset.prod_le_prod
  · intro i _; norm_num
  · intro i hi
    have hqi := hq i hi
    have hei := he i hi
    have hq1 : (1 : ℚ) ≤ q i := by linarith
    have hpow : q i ≤ q i ^ e i := by
      calc q i = q i ^ 1 := (pow_one _).symm
        _ ≤ q i ^ e i := pow_le_pow_right₀ hq1 hei
    have hpos : 0 < q i := by linarith
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2)]
    have h1 : 0 ≤ 1 + 1 / q i := by positivity
    calc 3 / 2 * 2 ≤ q i * (1 + 1 / q i) := by
          rw [mul_add, mul_one_div_cancel hpos.ne']; linarith
      _ ≤ q i ^ e i * (1 + 1 / q i) := mul_le_mul_of_nonneg_right hpow h1
