import OMAStatements.S_mo_468544

open OMA.S_mo_468544

private theorem semiaxis_sub_focal_pos : 0 < a - c := by
  have h : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold a c
  linarith

private theorem exists_crest_above (t : ℝ) :
    ∃ x > t, Real.sin (2 * x) = 1 ∧ Real.cos (2 * x) = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / Real.pi)
  let x := Real.pi / 4 + (n : ℝ) * Real.pi
  have h : t < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
  have hx : t < x := by
    dsimp only [x]
    linarith [Real.pi_pos]
  have phase : 2 * x = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    dsimp only [x]
    ring
  exact ⟨x, hx, by rw [phase, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two],
    by rw [phase, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]⟩

theorem OMA.solution : type_of% @OMA.S_mo_468544.main := by
  intro g θ hg hθ
  rintro ⟨x₀, E, u, hmotion⟩
  let B := c / (a - c) ^ 2
  let K := (1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2
  have hd : 0 < a - c := semiaxis_sub_focal_pos
  have hd₂ : 0 < (a - c) ^ 2 := pow_pos hd _
  have hB : 0 < B := div_pos (by norm_num [c]) hd₂
  have hK : 0 ≤ K := add_nonneg (sq_nonneg _) (div_nonneg (by norm_num) hd₂.le)
  have hdown : 0 < g * Real.sin θ := mul_pos hg hθ
  let upper := (g * Real.cos θ / B) / 2 * K + g * ((a + c) * Real.cos θ)
  obtain ⟨x, hx, hs, hc⟩ :=
    exists_crest_above (max x₀ ((upper - E) / (g * Real.sin θ)))
  have hx₀ : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxE : upper - E < x * (g * Real.sin θ) :=
    (div_lt_iff₀ hdown).mp (lt_of_le_of_lt (le_max_right _ _) hx)
  obtain ⟨_, _, henergy, hnormal⟩ := hmotion x hx₀
  have hgap : gap x = a - c := by simp [gap, hs]
  have hgrade : grade x = 0 := hc
  have hvx : vx x = 0 := by simp [vx, hgrade]
  have hvy : vy x = 1 := by simp [vy, hs, hgap, ne_of_gt hd]
  have hnormal' : 0 ≤ -B * u x + g * Real.cos θ := by
    simpa [normalReaction, cy'', cy', hgrade, hgap, hvx, hvy, B, neg_div] using hnormal
  have hu : u x ≤ g * Real.cos θ / B := by
    apply (le_div_iff₀ hB).2
    linarith only [hnormal']
  have henergy' : u x / 2 * K + g * ((a + c) * Real.cos θ - x * Real.sin θ) = E := by
    simpa [kineticFactor, potential, cx, cy, cx', cy', hgap, hvx, hvy, K] using henergy
  have hkin : u x / 2 * K ≤ (g * Real.cos θ / B) / 2 * K :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu (by norm_num)) hK
  have hbound : E ≤ upper - x * (g * Real.sin θ) := calc
    E = u x / 2 * K + g * ((a + c) * Real.cos θ - x * Real.sin θ) := henergy'.symm
    _ ≤ (g * Real.cos θ / B) / 2 * K +
        g * ((a + c) * Real.cos θ - x * Real.sin θ) := add_le_add_left hkin _
    _ = upper - x * (g * Real.sin θ) := by
      dsimp only [upper]
      ring
  linarith only [hbound, hxE]
