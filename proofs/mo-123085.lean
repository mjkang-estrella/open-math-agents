import OMAStatements.S_mo_123085

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hp _ hR l u
  have hleft (i : Fin n) : (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    conv_lhs => rw [mulVec, dotProduct]
    conv_rhs => rw [mulVec, dotProduct, Finset.sum_div]
    simp only [mulVec_diagonal, hR]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hp i).ne', (hp j).ne']
  simp only [funext_iff, hleft, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  apply forall_congr'
  intro i
  rw [div_eq_iff (hp i).ne']
  constructor <;> (intro h; rw [h]; ring)
