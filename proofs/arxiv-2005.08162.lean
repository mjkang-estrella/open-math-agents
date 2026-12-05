import OMAStatements.S_arxiv_2005_08162
import Mathlib

open OMA.S_arxiv_2005_08162

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ ht det x
  have hδ' : δ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hδ
  have hdet : det ≠ 0 := mul_ne_zero hδ' ht
  obtain ⟨a, b⟩ := t₁
  obtain ⟨c, e⟩ := t₂
  obtain ⟨x1, x2⟩ := x
  simp only [closureBracket] at *
  have hd : det = (δ ^ 2 - 1) * (a * e - b * c) := rfl
  constructor
  · rintro ⟨h1, h2⟩
    ext
    · show x1 = _
      rw [eq_div_iff hdet, hd]
      linear_combination (c + e * δ) * h1 - (a + b * δ) * h2
    · show x2 = _
      rw [eq_div_iff hdet, hd]
      linear_combination (-(c * δ + e)) * h1 + (a * δ + b) * h2
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hd] at hdet ⊢
    constructor <;>
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring
