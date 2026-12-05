import OMAStatements.S_arxiv_2411_02312

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02312.main := by
  intro K _ y hy h4 a b
  have hy2 : y ^ 2 ≠ 1 := by
    intro h; apply h4; rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h, one_pow]
  have hd2' : y ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr h4
  have hd1' : y ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hy2
  have e1 : ∀ n : ℤ, (y ^ 2) ^ n = (y ^ n) ^ 2 := by
    intro n; rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e2 : ∀ n : ℤ, y ^ (-n) = (y ^ n)⁻¹ := fun n => zpow_neg y n
  have e3 : y ^ (a + b) = y ^ a * y ^ b := zpow_add₀ hy a b
  have hu : y ^ a ≠ 0 := zpow_ne_zero a hy
  have hw : y ^ b ≠ 0 := zpow_ne_zero b hy
  simp only [OMA.S_arxiv_2411_02312.qint2, OMA.S_arxiv_2411_02312.qint, e1, e2]
  rw [e3]
  have e4 : y ^ (2 : ℤ) = y ^ 2 := zpow_ofNat y 2
  rw [e4]
  generalize y ^ a = u at hu ⊢
  generalize y ^ b = w at hw ⊢
  have hd1 : y - y⁻¹ = (y ^ 2 - 1) / y := by field_simp
  have hd2 : y ^ 2 - (y ^ 2)⁻¹ = (y ^ 4 - 1) / y ^ 2 := by field_simp
  rw [hd1, hd2]
  constructor
  · field_simp
    ring
  · field_simp
    ring
