import OMAStatements.S_mo_422913

namespace OMA.X_mo_422913

theorem skew_form (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.transpose = -X) :
    X = !![0, X 0 1, X 0 2; -X 0 1, 0, X 1 2; -X 0 2, -X 1 2, 0] := by
  have s : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.transpose_apply] using this
  have d : ∀ i, X i i = 0 := fun i => by
    have h := s i i
    have h2 : (2 : ℝ) * X i i = 0 := by
      rw [two_mul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d, s 0 1, s 0 2, s 1 2]

theorem solve (a u w v : ℝ) (ha : a ≠ 0) (h : a * u = w * v) : u = w / a * v := by
  rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm u a]
  exact h

end OMA.X_mo_422913

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro X hX hX0 Y hY
  rw [OMA.X_mo_422913.skew_form X hX, OMA.X_mo_422913.skew_form Y hY] at *
  set a := X 0 1
  set b := X 0 2
  set c := X 1 2
  set d := Y 0 1
  set e := Y 0 2
  set f := Y 1 2
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h01 h02 h12
    have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hX0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2.1, hc.2.2]
    rcases hne with ha | hb | hc
    · have hd : d = d / a * a := (div_mul_cancel₀ d ha).symm
      have he : e = d / a * b := OMA.X_mo_422913.solve a e d b ha h12
      have hf : f = d / a * c := OMA.X_mo_422913.solve a f d c ha h02
      refine ⟨d / a, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hd, ← he, ← hf]
    · have hd : d = e / b * a := OMA.X_mo_422913.solve b d e a hb (by rw [mul_comm b d, mul_comm e a]; exact h12.symm)
      have he : e = e / b * b := (div_mul_cancel₀ e hb).symm
      have hf : f = e / b * c := OMA.X_mo_422913.solve b f e c hb h01
      refine ⟨e / b, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hd, ← he, ← hf]
    · have hd : d = f / c * a := OMA.X_mo_422913.solve c d f a hc (by rw [mul_comm c d, mul_comm f a]; exact h02.symm)
      have he : e = f / c * b := OMA.X_mo_422913.solve c e f b hc (by rw [mul_comm c e, mul_comm f b]; exact h01.symm)
      have hf : f = f / c * c := (div_mul_cancel₀ f hc).symm
      refine ⟨f / c, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hd, ← he, ← hf]
  · rintro ⟨k, hk⟩
    rw [hk, Matrix.mul_smul, Matrix.smul_mul]
