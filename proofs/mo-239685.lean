import OMAStatements.S_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hn hb x y z
  apply hn
  apply hn
  simp only [mul_add, hb]
  have hex (x y z : R) :
      h * (β x y * z - z * β x y) = (x*y-y*x)*z - z*(x*y-y*x) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc h z, hc z, mul_assoc z h, hb]
  rw [hex, hex, hex]
  noncomm_ring
