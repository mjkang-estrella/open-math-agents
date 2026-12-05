import OMAStatements.S_mo_73260

theorem OMA.solution : type_of% @OMA.S_mo_73260.main := by
  intro m₁ m₂ hm₁ hm x hx hi hz
  let a (i : Fin 3) := x i ^ m₁
  let f (z : ℝ) := z ^ ((m₂ : ℝ) / m₁)
  have ha (i : Fin 3) : a i ∈ Set.Ici 0 := (pow_pos (hx i) _).le
  have hf (i : Fin 3) : f (a i) = x i ^ m₂ := by
    dsimp [f, a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i).le, mul_div_cancel₀]
    · exact Real.rpow_natCast _ _
    · exact_mod_cast hm₁.ne'
  have hlt : (1 : ℝ) < (m₂ : ℝ) / m₁ := by
    have hpos : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    exact (lt_div_iff₀ hpos).mpr (by simpa using (show (m₁ : ℝ) < m₂ by exact_mod_cast hm))
  have hne (i j : Fin 3) (hij : i ≠ j) : a i ≠ a j := by
    rcases lt_or_gt_of_ne (hi.ne hij) with h | h
    · exact (pow_lt_pow_left₀ h (hx i).le hm₁.ne').ne
    · exact (pow_lt_pow_left₀ h (hx j).le hm₁.ne').ne'
  have secant (i j k : Fin 3) (hij : a i < a j) (hjk : a j < a k) :
      (a k - a i) * f (a j) <
        (a k - a j) * f (a i) + (a j - a i) * f (a k) :=
    (strictConvexOn_rpow hlt).secant_strict_mono_aux1 (ha i) (ha k) hij hjk
  rw [Matrix.det_fin_three] at hz
  simp only [Matrix.of_apply, Matrix.cons_val_zero, pow_zero, one_mul] at hz
  change a 1 * x 2 ^ m₂ - a 2 * x 1 ^ m₂ -
      a 0 * x 2 ^ m₂ + a 2 * x 0 ^ m₂ +
      a 0 * x 1 ^ m₂ - a 1 * x 0 ^ m₂ = 0 at hz
  rw [← hf 0, ← hf 1, ← hf 2] at hz
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h₀₁ | h₁₀ <;>
    rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h₀₂ | h₂₀ <;>
    rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h₁₂ | h₂₁
  · nlinarith only [hz, secant 0 1 2 h₀₁ h₁₂]
  · nlinarith only [hz, secant 0 2 1 h₀₂ h₂₁]
  · linarith only [h₀₁,h₁₂,h₂₀]
  · nlinarith only [hz, secant 2 0 1 h₂₀ h₀₁]
  · nlinarith only [hz, secant 1 0 2 h₁₀ h₀₂]
  · linarith only [h₁₀,h₀₂,h₂₁]
  · nlinarith only [hz, secant 1 2 0 h₁₂ h₂₀]
  · nlinarith only [hz, secant 2 1 0 h₂₁ h₁₀]
