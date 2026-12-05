import OMAStatements.S_mo_334579

open OMA.S_mo_334579

private lemma displacement (a a' b b' c c' : E) {s t u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1) :
    ‖triangle a a' b b' c c' s u v - triangle a a' b b' c c' t u v‖ ≤
      |s-t| * budget a a' b b' c c' := by
  have he : triangle a a' b b' c c' s u v - triangle a a' b b' c c' t u v =
      (s-t) • ((1-u-v) • (a'-a) + u • (b'-b) + v • (c'-c)) := by
    unfold triangle move
    module
  rw [he,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold budget
  calc
    _ ≤ ‖(1-u-v) • (a'-a) + u • (b'-b)‖ + ‖v • (c'-c)‖ := norm_add_le _ _
    _ ≤ (‖(1-u-v) • (a'-a)‖ + ‖u • (b'-b)‖) + ‖v • (c'-c)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg (show 0 ≤ 1-u-v by linarith)]
      exact add_le_add (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith))) (mul_le_of_le_one_left (norm_nonneg _) (by linarith))

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a a' b b' c c' N hN
  suffices grid : ∀ (t u v : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ u → 0 ≤ v → u+v ≤ 1 → ‖triangle a a' b b' c c' t u v‖ = 1 → ∃ k : ℕ, k ≤ N ∧ |(k:ℝ)/N-t| ≤ 1/(N:ℝ) ∧ residual a a' b b' c c' ((k:ℝ)/N) u v ≤ budget a a' b b' c c' / N by
    refine ⟨grid,?_⟩
    intro h ⟨t,u,v,ht,ht',hu,hv,huv,he⟩
    obtain ⟨k,hk,_,hr⟩ := grid t u v ht ht' hu hv huv he
    exact (h k hk u v hu hv huv).not_ge hr
  
  intro t u v ht ht' hu hv huv he
  let k := ⌊t*(N:ℝ)⌋₊
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hlow : (k:ℝ) ≤ t*N := Nat.floor_le (by positivity)
  have hhigh : t*N < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkt : (k:ℝ)/N ≤ t := (div_le_iff₀ hn).mpr hlow
  have hdis : |(k:ℝ)/N-t| ≤ 1/(N:ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hkt)]
    field_simp; linarith
  refine ⟨k,?_,hdis,?_⟩
  · exact_mod_cast (hlow.trans (show t*(N:ℝ) ≤ N by nlinarith))
  · unfold OMA.S_mo_334579.residual
    rw [← he]
    calc
      _ ≤ _ := abs_norm_sub_norm_le _ _
      _ ≤ _ := displacement _ _ _ _ _ _ hu hv huv
      _ ≤ 1/(N:ℝ) * budget a a' b b' c c' := mul_le_mul_of_nonneg_right hdis (by unfold budget; positivity)
      _ = _ := by ring

