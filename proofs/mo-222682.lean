import OMAStatements.S_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  have had : a * (a + d) = 2 := by linear_combination h1 + h5
  have hs : a + d ≠ 0 := by
    intro h
    rw [h, mul_zero] at had
    norm_num at had
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hs
  have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right hs
  subst hb hc
  have ha2 : a ^ 2 = 1 := by linear_combination h1
  have hda : d = a := by linear_combination (-d) * ha2 + a * h5
  subst hda
  have : (d - 1) * (d + 1) = 0 := by linear_combination ha2
  rcases mul_eq_zero.mp this with h | h
  · left
    exact ⟨by linear_combination h, rfl, rfl, by linear_combination h⟩
  · right
    exact ⟨by linear_combination h, rfl, rfl, by linear_combination h⟩
