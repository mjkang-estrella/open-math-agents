import OMAStatements.S_mo_238590

open OMA.S_mo_238590

theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  let t := 1 / (C + 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := (div_lt_iff₀ (by positivity : 0 < C + 2)).2 (by linarith)
  have hCt : C * t < 1 := by
    dsimp [t]
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨t, ht, ht1, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_right hCt ht]
  · rw [Matrix.det_fin_two]
    simp [A, Matrix.one_apply]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A] <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg t]
