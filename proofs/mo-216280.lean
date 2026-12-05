import OMAStatements.S_mo_216280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩, ⟨2 / 5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩,
      ⟨3 / 5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩⟩, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_216280.normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    nlinarith [sq_nonneg (s - 1 / 2)]
  · simp only [OMA.S_mo_216280.normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    nlinarith [sq_nonneg (s - 2 / 5)]
  · simp only [OMA.S_mo_216280.normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    nlinarith [sq_nonneg (s - 3 / 5)]
  · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
    have := h (3 / 2)
    simp only [OMA.S_mo_216280.normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at this
    nlinarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
