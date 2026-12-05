import OMAStatements.S_mo_312145

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  let f : PowerSeries A := PowerSeries.mk (fun _ => 1)
  refine ⟨f, ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, mul_sub, mul_one]
    ext n
    cases n with
    | zero => simp [f, PowerSeries.coeff_mk]
    | succ n => simp [f, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
  · intro h
    exact not_isNilpotent_one (by simpa [f, PowerSeries.coeff_mk] using h 1 le_rfl)
