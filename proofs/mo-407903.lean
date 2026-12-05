import OMAStatements.S_mo_407903

open Set Metric CStarAlgebra OMA.S_mo_407903

theorem OMA.solution : type_of% @OMA.S_mo_407903.main := by
  intro H _ _ _ M
  ext x
  let A := H →L[ℂ] H
  let F (y : A) := (1 / 2 : ℝ) • (y + 1)
  let G (p : A) := (2 : ℝ) • p - 1
  have hGF (y : A) : G (F y) = y := by dsimp [F, G]; module
  have hFG (p : A) : F (G p) = p := by dsimp [F, G]; module
  have hsmem (r : ℝ) {y : A} (hy : y ∈ M) : r • y ∈ M := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact M.toStarSubalgebra.smul_mem hy (r : ℂ)
  have hF (y : A) (hy : y ∈ sac M) : F y ∈ M ∧ 0 ≤ F y ∧ F y ≤ 1 := by
    refine ⟨hsmem _ (add_mem hy.1 (one_mem M)), ?_, ?_⟩
    · apply smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa using add_le_add_left hy.2.1 (1 : A)
    · calc
        F y ≤ (1 / 2 : ℝ) • ((1 : A) + 1) :=
          smul_le_smul_of_nonneg_left (add_le_add_left hy.2.2 1) (by norm_num)
        _ = 1 := by module
  have hG (p : A) (hm : p ∈ M) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : G p ∈ sac M := by
    refine ⟨sub_mem (hsmem _ hm) (one_mem M), ?_, ?_⟩
    · simpa [G] using sub_le_sub_right (smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₀) (1 : A)
    · calc
        G p ≤ (2 : ℝ) • (1 : A) - 1 :=
          sub_le_sub_right (smul_le_smul_of_nonneg_left h₁ (by norm_num)) 1
        _ = 1 := by module
  have hAff (a b : A) (t s : ℝ) (hts : t + s = 1) :
      t • F a + s • F b = F (t • a + s • b) := by
    dsimp [F]
    match_scalars <;> linarith
  constructor
  · intro hx
    let p := F x
    obtain ⟨hpM, hp₀, hp₁⟩ := hF x hx.1
    change p ∈ M at hpM
    change 0 ≤ p at hp₀
    change p ≤ 1 at hp₁
    have hpstar : star p = p := hp₀.isSelfAdjoint
    have hpp₀ : 0 ≤ p * p := Commute.mul_nonneg hp₀ hp₀ rfl
    have hpp₁ : p * p ≤ p := by
      have hc : Commute p (1 - p) := by show p * (1 - p) = (1 - p) * p; simp [mul_sub, sub_mul]
      simpa [mul_sub, sub_nonneg] using hc.mul_nonneg hp₀ (sub_nonneg.mpr hp₁)
    let q := (2 : ℝ) • p - p * p
    have hqM : q ∈ M := sub_mem (hsmem _ hpM) (mul_mem hpM hpM)
    have hq₀ : 0 ≤ q := by
      have hqeq : q = p + (p - p * p) := by dsimp [q]; module
      rw [hqeq]
      exact add_nonneg hp₀ (sub_nonneg.mpr hpp₁)
    have hq₁ : q ≤ 1 := by
      have he : (1 - p) * (1 - p) = 1 - q := by
        simp only [q, sub_mul, mul_sub, one_mul, mul_one]
        module
      rw [← sub_nonneg, ← he]
      exact Commute.mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hp₁) rfl
    have hmid : x ∈ openSegment ℝ (G (p * p)) (G q) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← hGF x]
      change (1 / 2 : ℝ) • G (p * p) + (1 / 2 : ℝ) • G q = G p
      dsimp [G, q]
      module
    have heq := hx.2 (hG _ (mul_mem hpM hpM) hpp₀ (hpp₁.trans hp₁))
      (hG q hqM hq₀ hq₁) hmid
    have hpp : p * p = p := by
      have h := congrArg F heq
      simpa only [hFG] using h
    rw [show x = G p from (hGF x).symm]
    refine ⟨(hG p hpM hp₀ hp₁).1, ?_, ?_⟩
    · simp [G, star_sub, star_smul, hpstar]
    · simp only [G, sub_mul, mul_sub, mul_one, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hpp]
      module
  · rintro ⟨hxM, hxs, hxx⟩
    have hproj : IsStarProjection (F x) := by
      constructor
      · show F x * F x = F x
        simp only [F, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hxx]
        module
      · show star (F x) = F x
        change star ((1 / 2 : ℝ) • (x + 1)) = (1 / 2 : ℝ) • (x + 1)
        simp only [star_smul, star_trivial, star_add, hxs, star_one]
    have hext := isStarProjection_iff_mem_extremePoints_setOfPred_nonneg_inter_unitClosedBall.mp hproj
    have hF₀ : 0 ≤ F x := hext.1.1
    have hF₁ : F x ≤ 1 := (norm_le_one_iff_of_nonneg _ hF₀).mp (mem_closedBall_zero_iff.mp hext.1.2)
    have hx' : x ∈ sac M := hGF x ▸ hG _ (hsmem _ (add_mem hxM (one_mem M))) hF₀ hF₁
    refine ⟨hx', fun a ha b hb hs => ?_⟩
    obtain ⟨t, s, ht, hs, hts, he⟩ := hs
    have hFa : F a ∈ {y : A | 0 ≤ y} ∩ closedBall 0 1 :=
      ⟨(hF a ha).2.1, mem_closedBall_zero_iff.mpr ((norm_le_one_iff_of_nonneg _ (hF a ha).2.1).mpr (hF a ha).2.2)⟩
    have hFb : F b ∈ {y : A | 0 ≤ y} ∩ closedBall 0 1 :=
      ⟨(hF b hb).2.1, mem_closedBall_zero_iff.mpr ((norm_le_one_iff_of_nonneg _ (hF b hb).2.1).mpr (hF b hb).2.2)⟩
    have h := hext.2 hFa hFb ⟨t, s, ht, hs, hts, (hAff a b t s hts).trans (congrArg F he)⟩
    simpa only [hGF] using congrArg G h
