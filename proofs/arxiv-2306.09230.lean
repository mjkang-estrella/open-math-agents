import OMAStatements.S_arxiv_2306_09230
import Mathlib

open Finset
open OMA.S_arxiv_2306_09230

namespace OMA.X_arxiv_2306_09230

private theorem zero_factor (l : ℚ) (i k : ℕ) (hi : 1 ≤ i) (hik : i ≤ k)
    (hz : (((i : ℚ) - 1) * l - 4) * (((i : ℚ) - 2) * l - 5) *
      (((i : ℚ) - 2) * l - 6) = 0) : dimY l k = 0 := by
  unfold dimY
  have hp : (∏ j ∈ Icc 1 k,
      (((j : ℚ) - 1) * l - 4) * (((j : ℚ) - 2) * l - 5) * (((j : ℚ) - 2) * l - 6) /
        (((j : ℚ) * l - 1) * (((j : ℚ) - 1) * l - 2))) = 0 :=
    prod_eq_zero (mem_Icc.mpr ⟨hi,hik⟩) (by rw [hz, zero_div])
  rw [hp, mul_zero]

end OMA.X_arxiv_2306_09230

open OMA.X_arxiv_2306_09230 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro k hk
  unfold dimYstar
  exact ⟨zero_factor _ 5 k (by decide) (by omega) (by decide +kernel),
    zero_factor _ 6 k (by decide) (by omega) (by decide +kernel),
    zero_factor _ 4 k (by decide) (by omega) (by decide +kernel),
    zero_factor _ 6 k (by decide) (by omega) (by decide +kernel),
    zero_factor _ 7 k (by decide) hk (by decide +kernel)⟩
