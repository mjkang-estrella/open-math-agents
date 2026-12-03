import OMAStatements.S_mo_477949

open OMA.S_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  have hB₀ : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [← e.sum_comp (fun i => ∑ j, w j * x i j), Fintype.sum_prod_type]
  unfold cost
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  field_simp
