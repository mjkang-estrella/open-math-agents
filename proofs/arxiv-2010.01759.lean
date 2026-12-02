import OMAStatements.S_arxiv_2010_01759

open Finset OMA.S_arxiv_2010_01759

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  refine prod_congr rfl fun j _ => congrArg (integerCoeff (γ j)) ?_
  let u := loweringUnit (MvPolynomial (Fin n) ℤ)
  have he : (r : ℤ) + -((r + j.val : ℕ) : ℤ) = -(j.val : ℤ) := by
    push_cast
    omega
  unfold kSeries
  change (u.val ^ r) * ((u ^ (-((r + j.val : ℕ) : ℤ))).val * _) =
    (u ^ (-(j.val : ℤ))).val * _
  rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_add, he]
