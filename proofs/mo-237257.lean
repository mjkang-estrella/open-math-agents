import OMAStatements.S_mo_237257

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hX hi hv
  rw [variance_const_mul]
  have hsum := IndepFun.variance_sum (s := Finset.univ)
    (fun i _ => hX i) (fun i _ j _ h => hi i j h)
  have he : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    rw [Finset.sum_apply]
  rw [he, hsum]
  simp [hv, mul_assoc]
