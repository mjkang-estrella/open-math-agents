import OMAStatements.S_mo_496319

open Finset OMA.S_mo_496319

theorem OMA.solution : type_of% @OMA.S_mo_496319.main := by
  intro I _ _ S hS x hx
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  let w (i : I) : ℝ := if i ∈ S then 1/(S.card:ℝ) else 0
  have hw (i : I) : 0 ≤ w i := by
    by_cases h : i ∈ S <;> simp [w,h,hc.le]
  have hsum : ∑ i, w i = 1 := by
    classical
    simp only [w,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp
  refine ⟨w,hw,hsum,fun i hi => by simp [w,hi],fun i hi => by simp [w,hi],?_⟩
  rw [← hsum]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ S
  · rw [score,if_pos h]
    exact (mul_one (w i)).symm.le.trans (mul_le_mul_of_nonneg_left (one_le_prod (fun j _ => hx j)) (hw i))
  · simp [w,h]
