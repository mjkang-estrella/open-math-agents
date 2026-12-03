import OMAStatements.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    apply isUnit_iff_ne_zero.mpr
    intro h
    have he := congrArg Complex.re h
    simp at he
  · intro z
    constructor
    · intro h
      by_contra hz
      have he := h 1 (-z) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz))
      simp at he
    · rintro rfl a u hu
      simpa using hu
