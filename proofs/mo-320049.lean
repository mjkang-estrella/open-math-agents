import OMAStatements.S_mo_320049

open OMA.S_mo_320049

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hinj
  constructor
  · rintro ⟨hpos, hneg⟩ x y
    have hx : τ (x + τ x) = x + τ x := by simp [hτ, add_comm]
    have hy : τ (y + τ y) = y + τ y := by simp [hτ, add_comm]
    have hx' : τ (x - τ x) = -(x - τ x) := by simp [hτ, neg_sub]
    have hy' : τ (y - τ y) = -(y - τ y) := by simp [hτ, neg_sub]
    have h₁ := hpos (x + τ x) (y + τ y) hx
    have h₂ := hpos (x + τ x) (y - τ y) hx
    have h₃ := hpos (y + τ y) (x - τ x) hy
    have h₄ := hneg (x - τ x) (y - τ y) hx' hy'
    apply hinj
    calc
      _ = ((x + τ x) * (y + τ y) - (y + τ y) * (x + τ x)) +
          ((x + τ x) * (y - τ y) - (y - τ y) * (x + τ x)) +
          ((x - τ x) * (y + τ y) - (y + τ y) * (x - τ x)) +
          ((x - τ x) * (y - τ y) - (y - τ y) * (x - τ x)) := by noncomm_ring
      _ = _ := by
        rw [h₁, h₂, h₃, sub_self, sub_self, sub_self, zero_add, zero_add]
        rw [show (y - τ y) * (x - τ x) = -((x - τ x) * (y - τ y)) by rw [h₄, neg_neg]]
        abel
  · intro h
    refine ⟨fun x y hx => ?_, fun x y hx hy => ?_⟩
    · have he := h x y
      rw [hx, sub_self, zero_mul] at he
      have hh : x * y - y * x = 0 := hinj (by simpa using he)
      exact sub_eq_zero.mp hh
    · have he := h x y
      rw [hx, hy] at he
      have hh : x * y + y * x + (x * y + y * x) = 0 := by
        calc
          _ = (x - -x) * (y - -y) - ((x * y - y * x) + (x * y - y * x)) := by noncomm_ring
          _ = 0 := by rw [he, sub_self]
      have hz : x * y + y * x = 0 := hinj (by simpa using hh)
      exact eq_neg_of_add_eq_zero_left hz
