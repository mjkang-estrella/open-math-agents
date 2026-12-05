import OMAStatements.S_mo_97080

open Matrix OMA.S_mo_97080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97080.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]
  have hA : IsLaplacian A := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro i
      fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  have hstable : StarNegStable A := by
    intro z hz
    have he : z * (z + 2) = 0 := by
      simp [A, Matrix.det_fin_two, Matrix.map_apply] at hz
      linear_combination hz
    rcases mul_eq_zero.mp he with h0 | h2
    · exact Or.inl h0
    · right
      have hz' : z = -2 := by linear_combination h2
      norm_num [hz']
  let v : Fin 2 → ℝ := ![1, 0]
  let w : Fin 2 → ℝ := ![-1, 5]
  have hw : w ⬝ᵥ v ≤ 0 := by norm_num [v, w, dotProduct, Fin.sum_univ_two]
  have hstar := (h 2 A ⟨A, 1, hA, by simp, by simp⟩).2 v w hstable hw
  have hmat : A + vecMulVec v w = (!![-2, 6; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, v, w, Matrix.add_apply, Matrix.vecMulVec_apply]
  have hroot : (((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      (A + vecMulVec v w).map (fun x : ℝ => (x : ℂ))).det = 0 := by
    rw [hmat]
    norm_num [Matrix.det_fin_two, Matrix.map_apply]
  have hcontr := hstar 1 hroot
  norm_num at hcontr
