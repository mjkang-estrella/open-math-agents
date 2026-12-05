import OMAStatements.S_arxiv_2105_02686

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx₀ hr n hn hfn hfp
  dsimp only
  let D := ((n : ℝ) + 1) * f (n + 1) * f (n - 1) - n * (f n)^2
  let N := (((n : ℝ)^2 - 1) * f (n + 1) * f (n - 1)) - (n : ℝ)^2 * (f n)^2
  have ha := hr n
  have hb := hr (n - 1)
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at hb
  have hd : x₀ * D = f n * f (n - 1) := by
    dsimp [D]
    linear_combination f (n - 1) * ha - f n * hb
  have hd₀ : D ≠ 0 := fun hz => (mul_ne_zero hfn hfp) (by simpa [hz] using hd.symm)
  have hv : ν * D = N := by
    apply mul_left_cancel₀ hx₀
    calc
      x₀ * (ν * D) = ν * (f n * f (n - 1)) := by rw [mul_left_comm, hd]
      _ = x₀ * N := by
        dsimp [N]
        linear_combination (n : ℝ) * f n * hb - ((n : ℝ) - 1) * f (n - 1) * ha
  exact ⟨(eq_div_iff hd₀).2 hd, (eq_div_iff hd₀).2 hv⟩
