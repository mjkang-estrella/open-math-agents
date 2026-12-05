import OMAStatements.S_mo_362769

open OMA.S_mo_362769

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  intro h
  let b : Fin 3 → ℝ := ![0,1,3]
  have hp := h 0 0 (by norm_num) b (by intro j; fin_cases j <;> norm_num [b]) 2 (by norm_num)
  have hlose (c : ℝ) (hc : c<3) : ¬ Wins (Function.update b 0 c) 0 := by
    rintro ⟨_,h⟩
    have he := h 2 (by decide)
    norm_num [b,Function.update] at he
    exact (not_le_of_gt hc) he
  rw [utility,if_neg (hlose 2 (by norm_num)),utility,if_neg (hlose 0 (by norm_num))] at hp
  have hn : (2 : Fin 3) ≠ 0 := by decide
  have hb : b 2 = 3 := by rfl
  simp only [secondBid, Function.update_self, Function.update_of_ne hn, hb] at hp
  norm_num [show b 1 = 1 by rfl] at hp
