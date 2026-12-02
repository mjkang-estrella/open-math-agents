import OMAStatements.S_arxiv_2509_17590

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmg a ha
  let s := |σ|
  have hs : 0 < s := abs_pos.mpr (by intro hz; simp [hz] at hσ)
  have hs2 : s^2 = σ^2 := sq_abs _
  let l := (a+2*s)/s^2
  have hl : 0 < l := div_pos (by linarith) (sq_pos_of_pos hs)
  have hls : 2 ≤ l*s := by
    dsimp [l]
    field_simp [hs.ne']
    nlinarith [mul_pos ha hs]
  let C := s^2 * Real.exp (-l*a-2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (x : ℝ) : max (x-a) 0 ^ 2 ≤ C * Real.exp (l*x) := by
    by_cases hx : 0 ≤ x-a
    · rw [max_eq_left hx]
      have hle : (x-a)/s ≤ Real.exp ((x-a)/s-1) := by
        linarith [Real.add_one_le_exp ((x-a)/s-1)]
      have hpow := pow_le_pow_left₀ (div_nonneg hx hs.le) hle 2
      have he : 2*((x-a)/s-1) ≤ -l*a-2+l*x := by
        field_simp [hs.ne']
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hls)]
      have hbase : ((x-a)/s)^2 ≤ Real.exp (-l*a-2+l*x) := by
        refine hpow.trans ?_
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by simpa using he)
      dsimp [C]
      rw [mul_assoc, ← Real.exp_add]
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)] at hbase
      linarith
    · simp [max_eq_right (le_of_not_ge hx), mul_nonneg hC (Real.exp_pos _).le]
  have hm : (∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0)^2) ∂P) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (l^2*σ^2/2)) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (l*X ω)) ∂P :=
        lintegral_mono fun ω => by rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (hb _)
      _ = _ * (∫⁻ ω, ENNReal.ofReal (Real.exp (l*X ω)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := mul_le_mul_right (hmg l hl) _
  apply hm.trans
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  dsimp [C]
  rw [mul_assoc, ← Real.exp_add, ← hs2]
  have he : -l*a-2+l^2*s^2/2 = -(a^2/(2*s^2)) := by
    dsimp [l]
    field_simp [hs.ne']
    ring
  rw [he]
  nlinarith [mul_nonneg (sq_nonneg s) (Real.exp_pos (-(a^2/(2*s^2)))).le]
