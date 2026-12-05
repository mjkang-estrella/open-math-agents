import OMAStatements.S_arxiv_2209_13571

open Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  have hq' : 1 < q := by omega
  have hmono : StrictMono (fun n : ℕ => q^n) := pow_right_strictMono₀ hq'
  have hdom (u v : ℕ) (h : u < v) : 4*q^u < q^v := by
    calc
      _ < q^(u+1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (show 4 < q by omega) (Nat.pow_pos (show 0 < q by omega))
      _ ≤ _ := hmono.monotone (by omega)
  have hsorted (i j : ℕ) : q^i + q^j = q^(max i j) + q^(min i j) := by
    rcases le_total i j with h | h
    · simp [max_eq_right h,min_eq_left h,add_comm]
    · simp [max_eq_left h,min_eq_right h]
  constructor
  · constructor
    · intro h
      have hmax : max a b = max c d := by
        rw [hsorted a b, hsorted c d] at h
        rcases lt_trichotomy (max a b) (max c d) with hlt | he | hgt
        · have h' := hdom _ _ hlt
          have hle := hmono.monotone (min_le_max (a := a) (b := b))
          omega
        · exact he
        · have h' := hdom _ _ hgt
          have hle := hmono.monotone (min_le_max (a := c) (b := d))
          omega
      have hmin : min a b = min c d := by
        rw [hsorted a b, hsorted c d, hmax] at h
        exact hmono.injective (Nat.add_left_cancel h)
      rcases le_total a b with h₁ | h₁ <;> rcases le_total c d with h₂ | h₂
      · exact Or.inl ⟨by simpa [min_eq_left h₁,min_eq_left h₂] using hmin,
          by simpa [max_eq_right h₁,max_eq_right h₂] using hmax⟩
      · exact Or.inr ⟨by simpa [min_eq_left h₁,min_eq_right h₂] using hmin,
          by simpa [max_eq_right h₁,max_eq_left h₂] using hmax⟩
      · exact Or.inr ⟨by simpa [max_eq_left h₁,max_eq_right h₂] using hmax,
          by simpa [min_eq_right h₁,min_eq_left h₂] using hmin⟩
      · exact Or.inl ⟨by simpa [max_eq_left h₁,max_eq_left h₂] using hmax,
          by simpa [min_eq_right h₁,min_eq_right h₂] using hmin⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · rfl
      · exact add_comm _ _
  · intro h
    let e := max b (max c d)
    have hbe : b ≤ e := le_max_left _ _
    have hce : c ≤ e := (le_max_left c d).trans (le_max_right _ _)
    have hde : d ≤ e := (le_max_right c d).trans (le_max_right _ _)
    have hpos (n : ℕ) : 0 < q^n := Nat.pow_pos (by omega)
    by_cases ha : e < a
    · have hh := hdom _ _ ha
      have hb := hmono.monotone hbe
      have hc := hmono.monotone hce
      have hd := hmono.monotone hde
      omega
    · have hh := hmono.monotone (le_of_not_gt ha)
      have he : e = b ∨ e = c ∨ e = d := by
        rcases max_choice b (max c d) with h | h
        · exact Or.inl h
        · exact Or.inr ((max_choice c d).imp (h.trans ·) (h.trans ·))
      rcases he with h | h | h <;> rw [h] at hh <;>
        have := hpos b <;> have := hpos c <;> have := hpos d <;> omega
