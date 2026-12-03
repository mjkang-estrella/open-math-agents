import OMAStatements.S_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  rw [show k*p*(k*s)-k*q*(k*r)=k^2*(p*s-q*r) by ring]
  unfold OMA.S_mo_234651.quartic
  field_simp
  <;> ring
