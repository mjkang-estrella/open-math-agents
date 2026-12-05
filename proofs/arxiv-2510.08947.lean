import OMAStatements.S_arxiv_2510_08947

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqd h0 hrec
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqd' : q * ((d : ℝ) - 2) < (d : ℝ) - α := by
    rwa [lt_div_iff₀ hd2] at hqd
  set δ := τ 1 - τ 0 with hδ
  have hδpos : 0 < δ := by
    rw [hδ, hrec 0, h0]
    nlinarith
  have hinc : ∀ j, τ (j + 1) - τ j = q ^ j * δ := by
    intro j
    induction j with
    | zero => simp [hδ]
    | succ j ih =>
      linear_combination hrec (j + 1) - hrec j + q * ih
  have hmono : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have := hinc j
    have : 0 < q ^ j * δ := mul_pos (pow_pos hq j) hδpos
    linarith
  refine ⟨hmono, fun t ht htL => ?_⟩
  have hex : ∃ j, t ≤ τ j := by
    by_cases hq1 : 1 ≤ q
    · have hlow : ∀ j : ℕ, τ 0 + j * δ ≤ τ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hinc j
          have h2 : δ ≤ q ^ j * δ := le_mul_of_one_le_left hδpos.le (one_le_pow₀ hq1)
          push_cast
          linarith
      obtain ⟨j, hj⟩ := exists_nat_ge ((t - τ 0) / δ)
      refine ⟨j, ?_⟩
      have := hlow j
      rw [div_le_iff₀ hδpos] at hj
      linarith
    · push Not at hq1
      have hL := htL hq1
      set Lm := (2 - α) / (1 - q) with hLm
      have h1q : 0 < 1 - q := by linarith
      have hLeq : Lm * q + 2 - α = Lm := by
        rw [hLm]; field_simp; ring
      have hclosed : ∀ j : ℕ, τ j = Lm + (τ 0 - Lm) * q ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [hrec j, ih, pow_succ]
          linear_combination hLeq
      have hpos : 0 < (Lm - t) / (Lm - τ 0) := div_pos (by linarith) (by linarith)
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos hq1
      refine ⟨j, ?_⟩
      rw [hclosed j]
      rw [lt_div_iff₀ (by linarith)] at hj
      nlinarith
  classical
  let j₀ := Nat.find hex
  have hj₀ : t ≤ τ j₀ := Nat.find_spec hex
  have hj₀pos : 1 ≤ j₀ := by
    by_contra h
    have : j₀ = 0 := by omega
    rw [this] at hj₀
    linarith
  refine ⟨j₀, hj₀pos, hj₀, ?_⟩
  have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
  push Not at this
  exact this
