import OMAStatements.S_arxiv_2208_10595

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  intro a₀ b₀ c₀ ha hab hbc he hc
  by_contra! h
  let a : ℤ := a₀
  let b : ℤ := b₀
  let c : ℤ := c₀
  have ha' : 1 ≤ a := by dsimp [a]; exact_mod_cast (show 1 ≤ a₀ by omega)
  have hab' : a ≤ b := by dsimp [a,b,c]; exact_mod_cast hab
  have hbc' : b ≤ c := by dsimp [a,b,c]; exact_mod_cast hbc
  have hc' : 2 < c := by dsimp [a,b,c]; exact_mod_cast hc
  have he' : a^2+b^2+c^2=3*a*b*c := by dsimp [a,b,c]; exact_mod_cast he
  have h' : c ≤ a*b+1 := by dsimp [a,b,c]; exact_mod_cast h
  have hb : 1 ≤ b := ha'.trans hab'
  have habb : b ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0≤b by linarith)]
  have hp : 0 ≤ (c-b)*(3*a*b-c-b) := mul_nonneg (by linarith) (by linarith)
  have hle : (3*a-2)*b^2 ≤ a^2 := by nlinarith
  have hsq : a^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab') (show 0≤a+b by linarith)]
  have hA : a=1 := by
    by_contra hneq
    have hA' : 2 ≤ a := by omega
    have hB : 0 < b^2 := sq_pos_of_ne_zero (by omega)
    have ht := mul_pos (show 0 < 3*a-3 by linarith) hB
    nlinarith
  rw [hA] at hle he'
  have hB : b=1 := by nlinarith [mul_nonneg (show 0 ≤ b-1 by linarith) (show 0≤b+1 by linarith)]
  rw [hB] at he'
  nlinarith [mul_pos (show 0<c-1 by linarith) (show 0<c-2 by linarith)]
