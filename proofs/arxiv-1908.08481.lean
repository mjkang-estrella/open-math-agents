import OMAStatements.S_arxiv_1908_08481

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_08481.main := by
  intro S _ rev s π ω _ _ hs _ _ _ hn _ _ _ hb hu a b h
  induction h with
  | rel a b h =>
    by_cases he : a=b
    · subst b
      rfl
    have hp : 0 < ω a (rev b) := h.elim id (fun hp => hu a b ▸ hp)
    have heq := hb a b he
    rw [← hu a b] at heq
    apply (div_eq_div_iff (hs (rev a) |>.1.ne') (hs (rev b) |>.1.ne')).2
    apply mul_left_cancel₀ hp.ne'
    simpa only [mul_left_comm,mul_comm,mul_assoc] using heq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
