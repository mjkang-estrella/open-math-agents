import OMAStatements.S_arxiv_2509_06152
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  constructor
  · intro s
    have hpow : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      simpa only [Complex.ofReal_ofNat] using
        (Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s))
    rw [show (s + 1) / 2 = s / 2 + 1 / 2 by ring, mul_assoc, Complex.Gamma_mul_Gamma_add_half,
      show 2 * (s / 2) = s by ring, sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one, hpow]
    ring
  · have hr := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at hr
    rw [mul_comm, hr]
    ring
