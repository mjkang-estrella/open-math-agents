import OMAStatements.S_mo_255410

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  intro n b s hc hs hv
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) < volume s := by
    simpa using hv
  letI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hvol
  exact ⟨x, x.property, fun he => hx (Subtype.ext he), hxs⟩
