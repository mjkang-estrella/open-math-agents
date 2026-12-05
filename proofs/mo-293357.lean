import OMAStatements.S_mo_293357

open OMA.S_mo_293357

theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨5, ?_⟩
  intro s s' hs _ _ hss hgap
  let a := Nat.sqrt s
  let r := s - a ^ 2
  let b := Nat.sqrt r
  let u := a ^ 2 + (b + 1) ^ 2
  have ha : a ^ 2 ≤ s := Nat.sqrt_le' s
  have har : a ^ 2 + r = s := Nat.add_sub_of_le ha
  have hr : r ≤ 2 * a := by
    have hx : s < (a + 1) ^ 2 := Nat.lt_succ_sqrt' s
    rw [add_pow_two] at hx
    omega
  have hb : b ^ 2 ≤ r := Nat.sqrt_le' r
  have hbr : r < (b + 1) ^ 2 := Nat.lt_succ_sqrt' r
  have hsu : s < u := by dsimp [u]; omega
  have hs'u : s' ≤ u := by
    by_contra! hc
    exact hgap u hsu hc ⟨a, b + 1, rfl⟩
  have hgap' : s' - s ≤ 2 * b + 1 := by
    have hbound : u = a ^ 2 + (b ^ 2 + 2 * b + 1) := by dsimp [u]; ring
    omega
  let t : ℝ := (s : ℝ) ^ ((1 : ℝ) / 4)
  have hsR : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have ht : 1 ≤ t := Real.one_le_rpow hsR (by norm_num)
  have ht₄ : t ^ 4 = s := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity) _ 4]
    norm_num
  have haR : (a : ℝ) ^ 2 ≤ s := by exact_mod_cast ha
  have hat : (a : ℝ) ≤ t ^ 2 := by
    have hc : (a : ℝ) ^ 2 ≤ (t ^ 2) ^ 2 := by rw [← pow_mul]; simpa [ht₄] using haR
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hc
  have hbR : (b : ℝ) ^ 2 ≤ 2 * (a : ℝ) := by exact_mod_cast hb.trans hr
  have hbt : (b : ℝ) ≤ 2 * t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg t]
  have hgapR : ((s' - s : ℕ) : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast hgap'
  change ((s' - s : ℕ) : ℝ) ≤ 5 * t
  linarith
