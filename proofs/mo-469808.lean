import OMAStatements.S_mo_469808
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  have hadd : arctan (1 / 5) + arctan (1 / 8) = arctan (1 / 3) := by
    rw [arctan_add] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_div] using four_mul_arctan_inv_5_sub_arctan_inv_239
  · simpa only [one_div] using arctan_inv_2_add_arctan_inv_3
  · simpa only [one_div] using two_mul_arctan_inv_2_sub_arctan_inv_7
  · simpa only [one_div] using two_mul_arctan_inv_3_add_arctan_inv_7
  · rw [add_assoc, hadd]
    simpa only [one_div] using arctan_inv_2_add_arctan_inv_3
