import OMAStatements.S_mo_366376

namespace OMA.X_mo_366376
open OMA.S_mo_366376
abbrev L2 := LowerSet (Fin 2)
theorem mem_row (I : L2) (x : Fin 2) : x ∈ row I ↔ ∃ a, Minimal (fun y => y ∉ I) a ∧ x ≤ a := by
  unfold row
  simp [mem_lowerClosure]
theorem fin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
theorem fin2_le : ∀ x : Fin 2, x ≤ 1 := by decide
theorem mem_bot' (x : Fin 2) : x ∉ (⊥ : L2) := by
  intro h; exact h
theorem mem_top' (x : Fin 2) : x ∈ (⊤ : L2) := trivial
theorem row_bot : row (⊥ : L2) = LowerSet.Iic 0 := by
  refine SetLike.ext fun x => ?_
  rw [mem_row, LowerSet.mem_Iic_iff]
  constructor
  · rintro ⟨a, ha, hx⟩
    have := ha.2 (y := 0) (mem_bot' 0) (Fin.zero_le a)
    exact hx.trans this
  · intro hx
    refine ⟨0, ⟨mem_bot' 0, fun y _ _ => Fin.zero_le y⟩, hx⟩
theorem row_Iic : row (LowerSet.Iic (0 : Fin 2)) = ⊤ := by
  refine SetLike.ext fun x => ?_
  rw [mem_row]
  simp only [LowerSet.mem_Iic_iff]
  refine ⟨fun _ => mem_top' x, fun _ => ⟨1, ⟨by decide, fun y hy _ => ?_⟩, ?_⟩⟩
  · revert hy; revert y; decide
  · exact fin2_le x
theorem row_top : row (⊤ : L2) = ⊥ := by
  refine SetLike.ext fun x => ?_
  rw [mem_row]
  constructor
  · rintro ⟨a, ha, _⟩
    exact absurd (mem_top' a) ha.1
  · intro h; exact absurd h (mem_bot' x)
theorem cases3 (I : L2) : I = ⊥ ∨ I = LowerSet.Iic 0 ∨ I = ⊤ := by
  by_cases h1 : (1 : Fin 2) ∈ I
  · right; right
    refine SetLike.ext fun x => ⟨fun _ => mem_top' x, fun _ => ?_⟩
    exact I.lower (fin2_le x) h1
  · by_cases h0 : (0 : Fin 2) ∈ I
    · right; left
      refine SetLike.ext fun x => ?_
      rw [LowerSet.mem_Iic_iff]
      have : x = 0 ∨ x = 1 := fin2 x
      rcases this with rfl | rfl
      · exact ⟨fun _ => le_refl _, fun _ => h0⟩
      · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · left
      refine SetLike.ext fun x => ⟨fun hx => ?_, fun hx => absurd hx (mem_bot' x)⟩
      have : x = 0 ∨ x = 1 := fin2 x
      rcases this with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
theorem bot_ne_Iic : (⊥ : L2) ≠ LowerSet.Iic 0 := by
  intro h
  have : (0 : Fin 2) ∈ (LowerSet.Iic 0 : L2) := by rw [LowerSet.mem_Iic_iff]
  rw [← h] at this
  exact mem_bot' 0 this
theorem Iic_ne_top : (LowerSet.Iic 0 : L2) ≠ ⊤ := by
  intro h
  have := mem_top' 1
  rw [← h, LowerSet.mem_Iic_iff] at this
  revert this; decide
theorem bne_top : (⊥ : L2) ≠ ⊤ := by
  intro h
  have := mem_top' 1
  rw [← h] at this
  exact mem_bot' 1 this
end OMA.X_mo_366376

open OMA.S_mo_366376 OMA.X_mo_366376 in
theorem OMA.solution : type_of% @OMA.S_mo_366376.main := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h ⊥ ⊤ ⊤
    simp only [OMA.S_mo_366376.star, bot_inf_eq, top_inf_eq, inf_top_eq,
      row_bot, row_top, row_Iic, sup_idem, inf_idem, inf_bot_eq, sup_top_eq] at this
    exact bne_top this.symm
  · rintro ⟨e, he⟩
    rcases cases3 e with rfl | rfl | rfl
    · have := he ⊤
      simp only [OMA.S_mo_366376.star, bot_sup_eq, bot_inf_eq, row_bot, top_inf_eq] at this
      exact Iic_ne_top this
    · have := he ⊥
      simp only [OMA.S_mo_366376.star, sup_bot_eq, inf_bot_eq, row_bot, inf_idem] at this
      exact bot_ne_Iic this.symm
    · have := he ⊤
      simp only [OMA.S_mo_366376.star, sup_idem, inf_idem, row_top, inf_bot_eq] at this
      exact bne_top this
