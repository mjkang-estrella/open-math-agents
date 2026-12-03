import OMAStatements.S_mo_231932

open OMA.S_mo_231932

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp'
  have hq : 0 < 1 - p := by linarith
  constructor
  · intro x hx hx'
    by_cases h : x < p
    · simp only [enc, if_pos h, dec, if_true]
      exact ⟨div_nonneg hx hp.le, (div_lt_one hp).mpr h, by field_simp⟩
    · simp only [enc, if_neg h, dec, Bool.false_eq_true, if_false]
      refine ⟨div_nonneg (by linarith) hq.le, (div_lt_one hq).mpr (by linarith), ?_⟩
      field_simp <;> ring
  · intro b u hu hu'
    cases b
    · have hpu : p ≤ p + (1-p)*u := by nlinarith [mul_nonneg hq.le hu]
      have hval : p+(1-p)*u < 1 := by nlinarith [mul_pos hq (sub_pos.mpr hu')]
      simp only [dec, Bool.false_eq_true, if_false, enc, if_neg (not_lt.mpr hpu)]
      refine ⟨hp.le.trans hpu, hval, ?_⟩
      congr 1
      field_simp <;> ring
    · have hpu : p*u < p := by nlinarith [mul_pos hp (sub_pos.mpr hu')]
      simp only [dec, if_true, enc, if_pos hpu]
      refine ⟨mul_nonneg hp.le hu, hpu.trans hp', ?_⟩
      congr 1
      field_simp
