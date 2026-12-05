import OMAStatements.S_arxiv_1905_06602

open OMA.S_arxiv_1905_06602 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  obtain ⟨hxC0, hxC1⟩ := hxC
  obtain ⟨hxD0, hxD1⟩ := hxD
  obtain ⟨hyC0, hyC1⟩ := hyC
  obtain ⟨hyD0, hyD1⟩ := hyD
  set d := 1 - (xC - xD) * (yC - yD) with hd
  have hdpos : 0 < d := by
    have h1 : (xC - xD) * (yC - yD) < 1 := by
      have : |xC - xD| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have : |yC - yD| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have := abs_mul (xC - xD) (yC - yD)
      have : |(xC - xD) * (yC - yD)| < 1 := by
        rw [abs_mul]
        calc |xC - xD| * |yC - yD| ≤ |xC - xD| * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < 1 := by linarith
      exact lt_of_abs_lt this
    rw [hd]; linarith
  have hd0 : d ≠ 0 := hdpos.ne'
  have hd0' : 1 - (xC - xD) * (yC - yD) ≠ 0 := by rw [← hd]; exact hd0
  set x := (xD + (xC - xD) * yD) / d with hx
  set y := (yD + (yC - yD) * xD) / d with hy
  have hxd : x * d = xD + (xC - xD) * yD := by rw [hx]; field_simp
  have hyd : y * d = yD + (yC - yD) * xD := by rw [hy]; field_simp
  have heq : equilibrium xC xD yC yD = ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := by
    simp only [equilibrium, hx, hy, hd]
  rw [heq]
  clear_value x y d
  constructor
  · rintro ⟨hnn, hsum, hfix⟩
    have e0 := congrFun hfix 0
    have e1 := congrFun hfix 1
    have e2 := congrFun hfix 2
    simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2
    simp only [Fin.sum_univ_four] at hsum
    have hA : p 0 + p 1 = xD + (xC - xD) * (p 0 + p 2) := by
      linear_combination -(e0 + e1) + xD * hsum
    have hB : p 0 + p 2 = yD + (yC - yD) * (p 0 + p 1) := by
      linear_combination -(e0 + e2) + yD * hsum
    have hα : p 0 + p 1 = x := by
      apply mul_right_cancel₀ hd0
      rw [hxd, hd]
      linear_combination hA + (xC - xD) * hB
    have hβ : p 0 + p 2 = y := by
      apply mul_right_cancel₀ hd0
      rw [hyd, hd]
      linear_combination hB + (yC - yD) * hA
    have h0 : p 0 = x * y := by
      apply mul_right_cancel₀ hd0
      have hp1 : p 1 = x - p 0 := by linear_combination hα
      have hp2 : p 2 = y - p 0 := by linear_combination hβ
      have hp3 : p 3 = 1 - x - y + p 0 := by linear_combination hsum - hα - hβ
      rw [hp1, hp2, hp3] at e0
      have key : x * y * d = xD * yC * x + xC * yD * y + xD * yD * (1 - x - y) := by
        rw [hx, hy, hd]; field_simp; ring
      rw [key]
      rw [hd]
      linear_combination -e0
    funext i
    fin_cases i
    · simpa using h0
    · simp; linear_combination hα - h0
    · simp; linear_combination hβ - h0
    · simp; linear_combination hsum - hα - hβ + h0
  · rintro rfl
    have hx0 : 0 ≤ x := by
      rw [hx]; apply div_nonneg _ hdpos.le; nlinarith
    have hx1 : 0 ≤ 1 - x := by
      have : (1 - x) * d = (1 - xD) * (1 - yC) + (1 - xC) * yC := by
        rw [sub_mul, one_mul, hxd, hd]; ring
      have h2 : 0 ≤ (1 - x) * d := by rw [this]; nlinarith
      exact nonneg_of_mul_nonneg_left h2 hdpos
    have hy0 : 0 ≤ y := by
      rw [hy]; apply div_nonneg _ hdpos.le; nlinarith
    have hy1 : 0 ≤ 1 - y := by
      have : (1 - y) * d = (1 - yD) * (1 - xC) + (1 - yC) * xC := by
        rw [sub_mul, one_mul, hyd, hd]; ring
      have h2 : 0 ≤ (1 - y) * d := by rw [this]; nlinarith
      exact nonneg_of_mul_nonneg_left h2 hdpos
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> positivity
    · simp [Fin.sum_univ_four]; ring
    · funext i
      fin_cases i <;> simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        rw [hx, hy, hd] <;> field_simp <;> ring
