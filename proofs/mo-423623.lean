import OMAStatements.S_mo_423623

open OMA.S_mo_423623 Set

theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn
  dsimp only
  let r : ℝ := (n : ℝ) / 2
  have hr : 1 ≤ r := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [r]
    linarith
  have hr₀ : 0 < r := by linarith
  have fill (b s : ℝ) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (hsum : ∑ i, z i ≤ 1) :
      (fun j => b + s * z j) ∈ convexHull ℝ (range (vertices n b s)) := by
    let w : Option (Fin n) → ℝ
      | none => 1 - ∑ i, z i
      | some i => z i
    refine mem_convexHull_of_exists_fintype w (vertices n b s) ?_ ?_ (fun i => mem_range_self i) ?_
    · rintro (_ | i)
      · exact sub_nonneg.mpr hsum
      · exact hz i
    · rw [univ_option, Finset.sum_insertNone]
      dsimp [w]
      ring
    · ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, univ_option,
        Finset.sum_insertNone, w, vertices]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_zero]
      simp [Finset.sum_ite_eq', mul_comm]
      ring
  change (∀ v j, |vertices n 0 r v j| ≤ r ∧ |vertices n 1 (-r) v j| ≤ r) ∧ _
  refine ⟨?_, ?_⟩
  · rintro (_ | i) j
    · simp only [vertices, abs_zero, abs_one]
      exact ⟨hr₀.le, hr⟩
    · by_cases hij : i = j
      · simp only [vertices, if_pos hij, zero_add, abs_of_pos hr₀]
        exact ⟨le_rfl, abs_le.mpr (by constructor <;> linarith)⟩
      · simp only [vertices, if_neg hij, add_zero, abs_zero, abs_one]
        exact ⟨hr₀.le, hr⟩
  · intro x hx
    by_cases h : ∑ i, x i ≤ r
    · apply Or.inl
      let z (i : Fin n) := x i / r
      have hz : (fun i => 0 + r * z i) = x := by
        funext i
        dsimp [z]
        field_simp
        ring
      rw [← hz]
      exact fill 0 r z (fun i => div_nonneg (hx i).1 hr₀.le)
        (by simpa [z, ← Finset.sum_div, div_le_iff₀ hr₀] using h)
    · apply Or.inr
      let z (i : Fin n) := (1 - x i) / r
      have hz : (fun i => 1 + (-r) * z i) = x := by
        funext i
        dsimp [z]
        field_simp
        ring
      rw [← hz]
      apply fill 1 (-r) z (fun i => div_nonneg (sub_nonneg.mpr (hx i).2) hr₀.le)
      rw [show (∑ i, z i) = (∑ i : Fin n, (1 - x i)) / r by simp [z, ← Finset.sum_div],
        div_le_iff₀ hr₀, one_mul, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp [r] at h ⊢
      linarith
