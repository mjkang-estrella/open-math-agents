import OMAStatements.S_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hl hr
  refine ⟨?_, ?_⟩
  · intro x hx
    have hbx : b x ≠ 0 := fun he => hx (b.injective (he.trans b.map_zero.symm))
    exact a.bijective.comp ((hl (b x) hbx).comp c.bijective)
  · intro y hy
    have hcy : c y ≠ 0 := fun he => hy (c.injective (he.trans c.map_zero.symm))
    exact a.bijective.comp ((hr (c y) hcy).comp b.bijective)
