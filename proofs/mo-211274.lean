import OMAStatements.S_mo_211274

open Matrix OMA.S_mo_211274
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  classical
  let f (A : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
    if A 0 0 = 0 then diagonal ![1, 0] else diagonal ![0, 1]
  have hf (A : Matrix (Fin 1) (Fin 1) ℂ) : (f A).PosSemidef := by
    unfold f
    split <;> apply Matrix.posSemidef_diagonal_iff.mpr <;> intro i <;> fin_cases i <;> norm_num
  refine ⟨1, 2, f, fun A _ => hf A, fun A _ => (hf A).isHermitian, ?_, ?_, ?_⟩
  · intro h
    let v : (Fin 2 × Fin 2) → ℂ := fun i => if i.2 = 0 then if i.1 = 0 then 1 else -1 else 0
    have he := (h 2 1 Matrix.PosSemidef.one).dotProduct_mulVec_nonneg v
    norm_num [amplify, f, v, Matrix.one_apply, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Complex.le_def] at he
  · rintro ⟨L, hL⟩
    have he : f 0 = 0 := (hL 0).symm.trans (map_zero L)
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
    have hzz : (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 0 := rfl
    norm_num [f, hzz] at h
  · refine ⟨0, ?_⟩
    intro c he
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) he
    simp [f] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)
