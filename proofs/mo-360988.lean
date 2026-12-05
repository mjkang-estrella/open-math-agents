import OMAStatements.S_mo_360988

theorem OMA.solution : type_of% @OMA.S_mo_360988.main := by
  intro n A B hA hB
  have hBq : (B.det : ℚ) ≠ 0 := by exact_mod_cast hB
  have key : OMA.S_mo_360988.overRat A * (OMA.S_mo_360988.overRat B)⁻¹ =
      Matrix.of (fun i j => ((A * B.adjugate) i j : ℚ) / (B.det : ℚ)) := by
    unfold OMA.S_mo_360988.overRat
    rw [Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.mul_smul, ← map_mul]
    ext i j
    simp [div_eq_inv_mul]
  rw [key]
  constructor
  · rintro ⟨C, hC⟩ i j
    have := congrFun (congrFun hC i) j
    simp at this
    refine ⟨C i j, ?_⟩
    rw [eq_div_iff hBq] at this
    exact_mod_cast this.symm.trans (mul_comm _ _)
  · intro h
    choose C hC using h
    refine ⟨Matrix.of (fun i j => C i j), ?_⟩
    ext i j
    simp [hC i j]
    field_simp
