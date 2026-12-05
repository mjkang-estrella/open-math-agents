import OMAStatements.S_arxiv_2201_07847

open OMA.S_arxiv_2201_07847

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_07847.main := by
  have lower (xs : List ℕ) (hn : xs ≠ []) (h₂ : ∀ a ∈ xs, 2 ≤ a) : 1 < hjValue xs := by
    induction xs with
    | nil => exact (hn rfl).elim
    | cons a xs ih =>
      have h₂a : (2 : ℚ) ≤ a := by exact_mod_cast h₂ a (by simp)
      by_cases hxs : xs = []
      · subst xs
        simp only [hjValue, inv_zero, sub_zero]
        linarith
      · have hlo := ih hxs (fun b hb => h₂ b (List.mem_cons_of_mem a hb))
        have hi : (hjValue xs)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlo
        rw [hjValue]
        linarith
  have rep (m : ℕ) (hm : 0 < m) : hjValue (List.replicate m 2) = ((m : ℚ) + 1) / m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hz : m = 0
      · subst m
        norm_num [hjValue]
      · rw [List.replicate_succ, hjValue, ih (by omega), inv_div]
        push_cast
        have hq : (m : ℚ) + 1 ≠ 0 := by positivity
        field_simp
        ring
  intro r hr xs
  constructor
  · rintro ⟨hn, h₂, hval⟩
    induction xs generalizing r with
    | nil => exact (hn rfl).elim
    | cons a xs ih =>
      have hrq : (2 : ℚ) ≤ r := by exact_mod_cast hr
      have hr₁ : 0 < (r : ℚ) - 1 := by linarith
      have hle : (r : ℚ) / ((r : ℚ) - 1) ≤ 2 := (div_le_iff₀ hr₁).2 (by linarith)
      have h₂a : (2 : ℚ) ≤ a := by exact_mod_cast h₂ a (by simp)
      have h₂xs : ∀ b ∈ xs, 2 ≤ b := fun b hb => h₂ b (List.mem_cons_of_mem a hb)
      rw [hjValue] at hval
      by_cases hz : xs = []
      · subst xs
        simp only [hjValue, inv_zero, sub_zero] at hval
        have hA : (a : ℚ) ≤ 2 := hval.le.trans hle
        have hae : a = 2 := by
          have ha : (a : ℚ) = 2 := le_antisymm hA h₂a
          exact_mod_cast ha
        subst a
        have hre : (r : ℚ) = 2 := by
          have h := (eq_div_iff hr₁.ne').1 hval
          norm_num at h
          linarith
        have : r = 2 := by exact_mod_cast hre
        simp [this]
      · have hlo := lower xs hz h₂xs
        have hi := inv_lt_one_of_one_lt₀ hlo
        have hi₀ : 0 < (hjValue xs)⁻¹ := inv_pos.mpr (by linarith)
        have hA : (a : ℚ) < 3 := by linarith
        have ha : a = 2 := by
          have h₂' : 2 ≤ a := by exact_mod_cast h₂a
          have h₃' : a < 3 := by exact_mod_cast hA
          omega
        subst a
        have hgt : (r : ℚ) > 2 := by
          have he := (eq_div_iff hr₁.ne').1 hval
          nlinarith [mul_pos hi₀ hr₁]
        have hnr : 2 < r := by exact_mod_cast hgt
        have hi' : (hjValue xs)⁻¹ = ((r : ℚ) - 2) / ((r : ℚ) - 1) := by
          apply (eq_div_iff hr₁.ne').2
          linear_combination -((eq_div_iff hr₁.ne').1 hval)
        have ht : hjValue xs = ((r - 1 : ℕ) : ℚ) / (((r - 1 : ℕ) : ℚ) - 1) := by
          rw [← inv_inv (hjValue xs), hi', inv_div, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          congr 1
          ring
        rw [ih (r - 1) (by omega) hz h₂xs ht, ← List.replicate_succ]
        rw [show r - 1 - 1 + 1 = r - 1 by omega]
  · rintro rfl
    have hpos : 0 < r - 1 := by omega
    refine ⟨by simp [hpos.ne'], by simp, ?_⟩
    rw [rep _ hpos, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    congr 1
    ring
