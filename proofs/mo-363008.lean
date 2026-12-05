import OMAStatements.S_mo_363008

namespace OMA.X_mo_363008

abbrev E2 := EuclideanSpace ℝ (Fin 2)

theorem inner_e2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem two_d (u v d : E2) (hu : u ≠ 0) (hv : inner ℝ v u = 0) (hd : inner ℝ d u = 0)
    (hd0 : d ≠ 0) : ∃ t : ℝ, v = t • d := by
  rw [inner_e2] at hv hd
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push_neg at h; apply hu; ext i; fin_cases i <;> simp [h.1, h.2]
  have hd' : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := by
    intro h
    have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    apply hd0; ext i; fin_cases i <;> simp [h0, h1]
  have hcross : v 0 * d 1 - v 1 * d 0 = 0 := by
    rcases hu' with h | h
    · have : (v 0 * d 1 - v 1 * d 0) * u 0 = 0 := by linear_combination d 1 * hv - v 1 * hd
      exact (mul_eq_zero.mp this).resolve_right h
    · have : (v 0 * d 1 - v 1 * d 0) * u 1 = 0 := by linear_combination (-d 0) * hv + v 0 * hd
      exact (mul_eq_zero.mp this).resolve_right h
  refine ⟨(v 0 * d 0 + v 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2), ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination d 1 * hcross
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (-d 0) * hcross

theorem lower (O₁ O₂ : E2) (a : ℝ) (L : AffineSubspace ℝ E2)
    (huniq : ∃! p, p ∈ L ∧ dist p O₁ + dist p O₂ = 2 * a) :
    ∀ Q ∈ L, 2 * a ≤ dist Q O₁ + dist Q O₂ := by
  obtain ⟨P, ⟨hPL, hPs⟩, hPu⟩ := huniq
  intro Q hQ
  by_contra hlt
  push_neg at hlt
  have hPQ : P ≠ Q := by rintro rfl; linarith
  have hd : 0 < dist P Q := dist_pos.mpr hPQ
  let g : ℝ → ℝ := fun t => dist (AffineMap.lineMap P Q t) O₁ + dist (AffineMap.lineMap P Q t) O₂
  have hg : Continuous g :=
    ((AffineMap.lineMap_continuous).dist continuous_const).add
      ((AffineMap.lineMap_continuous).dist continuous_const)
  let T : ℝ := max 2 ((2 * a + dist P O₁) / dist P Q)
  have hT1 : (1 : ℝ) ≤ T := le_trans (by norm_num) (le_max_left _ _)
  have hgT : 2 * a ≤ g T := by
    have h1 : dist (AffineMap.lineMap P Q T) P = T * dist P Q := by
      rw [dist_lineMap_left, Real.norm_of_nonneg (by linarith)]
    have h2 : dist (AffineMap.lineMap P Q T) P ≤
        dist (AffineMap.lineMap P Q T) O₁ + dist O₁ P := dist_triangle _ _ _
    have h3 : 2 * a + dist P O₁ ≤ T * dist P Q := by
      have := le_max_right 2 ((2 * a + dist P O₁) / dist P Q)
      rw [div_le_iff₀ hd] at this
      exact this
    have h4 : 0 ≤ dist (AffineMap.lineMap P Q T) O₂ := dist_nonneg
    rw [dist_comm O₁ P] at h2
    show 2 * a ≤ dist (AffineMap.lineMap P Q T) O₁ + dist (AffineMap.lineMap P Q T) O₂
    linarith
  have hg1 : g 1 = dist Q O₁ + dist Q O₂ := by simp [g, AffineMap.lineMap_apply_one]
  obtain ⟨t, ⟨ht1, -⟩, hgt⟩ :=
    intermediate_value_Icc hT1 hg.continuousOn ⟨by rw [hg1]; linarith, hgT⟩
  have hR := hPu (AffineMap.lineMap P Q t) ⟨AffineMap.lineMap_mem t hPL hQ, hgt⟩
  have h5 := congrArg (fun X => dist X P) hR
  simp only [dist_lineMap_left, dist_self] at h5
  have h6 : 0 < ‖t‖ * dist P Q := mul_pos (by rw [Real.norm_eq_abs]; exact abs_pos.mpr (by linarith)) hd
  linarith

theorem key (O₁ O₂ C D A : E2) (a : ℝ) (hO : dist O₁ O₂ < 2 * a) (hCD : C ≠ D)
    (huniq : ∃! p, p ∈ line[ℝ, C, D] ∧ dist p O₁ + dist p O₂ = 2 * a)
    (hA : A ≠ O₁) (h1 : dist C A = dist C O₁) (h2 : dist D A = dist D O₁) :
    dist A O₂ = 2 * a := by
  have hlow := lower O₁ O₂ a _ huniq
  obtain ⟨P, ⟨hPL, hPs⟩, -⟩ := huniq
  have memC : C ∈ AffineSubspace.perpBisector O₁ A :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr h1.symm
  have memD : D ∈ AffineSubspace.perpBisector O₁ A :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr h2.symm
  have hLH : line[ℝ, C, D] ≤ AffineSubspace.perpBisector O₁ A := by
    apply affineSpan_le.mpr
    intro X hX
    rcases hX with h | h
    · rw [h]; exact memC
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact memD
  have hPd : dist P O₁ = dist P A := AffineSubspace.mem_perpBisector_iff_dist_eq.mp (hLH hPL)
  set M := midpoint ℝ O₁ A with hM
  set u : E2 := A - O₁ with hu_def
  have hu : u ≠ 0 := sub_ne_zero.mpr hA
  have hmem : ∀ X : E2, X ∈ AffineSubspace.perpBisector O₁ A ↔ inner ℝ (X - M) u = 0 := by
    intro X
    rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
    rfl
  have hC : inner ℝ (C - M) u = 0 := (hmem C).mp memC
  have hD : inner ℝ (D - M) u = 0 := (hmem D).mp memD
  have hHL : ∀ X : E2, inner ℝ (X - M) u = 0 → X ∈ line[ℝ, C, D] := by
    intro X hX
    obtain ⟨t, ht⟩ := two_d u (X - C) (D - C) hu
      (by rw [show X - C = (X - M) - (C - M) by abel, inner_sub_left, hX, hC, sub_zero])
      (by rw [show D - C = (D - M) - (C - M) by abel, inner_sub_left, hD, hC, sub_zero])
      (sub_ne_zero.mpr hCD.symm)
    have hX' : X = AffineMap.lineMap C D t := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ht]; abel
    rw [hX']
    exact AffineMap.lineMap_mem t (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _)
  have hHd : ∀ X : E2, inner ℝ (X - M) u = 0 → dist X O₁ = dist X A := fun X hX =>
    AffineSubspace.mem_perpBisector_iff_dist_eq.mp ((hmem X).mpr hX)
  let φ : E2 → ℝ := fun X => inner ℝ (X - M) u
  have hφA : 0 < φ A := by
    show 0 < inner ℝ (A - M) u
    have : A - M = (⅟2 : ℝ) • u := by
      rw [hM, ← vsub_eq_sub, right_vsub_midpoint, vsub_eq_sub]
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [invOf_eq_inv]; positivity
  have hφO : φ O₁ < 0 := by
    show inner ℝ (O₁ - M) u < 0
    have : O₁ - M = -((⅟2 : ℝ) • u) := by
      rw [hM, ← vsub_eq_sub, left_vsub_midpoint, vsub_eq_sub, hu_def, ← smul_neg, neg_sub]
    rw [this, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [invOf_eq_inv]
    have : 0 < (2 : ℝ)⁻¹ * ‖u‖ ^ 2 := by positivity
    linarith
  have hlin : ∀ X Y : E2, ∀ t : ℝ, φ (AffineMap.lineMap X Y t) = φ X + t * (φ Y - φ X) := by
    intro X Y t
    simp only [φ]
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show t • (Y - X) + X - M = t • ((Y - M) - (X - M)) + (X - M) by
        simp only [smul_sub]; abel,
      inner_add_left, real_inner_smul_left, inner_sub_left]
    ring
  have cross : ∀ X Y : E2, 0 < φ X → φ Y ≤ 0 → ∃ Q, Wbtw ℝ X Q Y ∧ φ Q = 0 := by
    intro X Y hX hY
    refine ⟨AffineMap.lineMap X Y (φ X / (φ X - φ Y)), ⟨φ X / (φ X - φ Y), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith
    · have hne : φ X - φ Y ≠ 0 := by intro h; linarith
      rw [hlin]; field_simp; ring
  by_cases hO2 : φ O₂ ≤ 0
  · obtain ⟨Q, hW, hQ⟩ := cross A O₂ hφA hO2
    have e1 := hW.dist_add_dist
    have hQd := hHd Q hQ
    have hlo := hlow Q (hHL Q hQ)
    have tri := dist_triangle A P O₂
    rw [dist_comm A Q] at e1
    rw [dist_comm A P] at tri
    apply le_antisymm <;> linarith
  · push_neg at hO2
    obtain ⟨Q, hW, hQ⟩ := cross O₂ O₁ hO2 hφO.le
    have e1 := hW.dist_add_dist
    have hlo := hlow Q (hHL Q hQ)
    rw [dist_comm O₂ Q, dist_comm O₂ O₁] at e1
    linarith

end OMA.X_mo_363008

open OMA.X_mo_363008 in
theorem OMA.solution : type_of% @OMA.S_mo_363008.main := by
  intro O₁ O₂ a C A B hO hC htan hA hB
  refine ⟨O₂, O₁, 2 * a, fun i => ⟨?_, ?_⟩⟩
  · exact key O₁ O₂ (C i) (C (i + 1)) (A i) a hO (hC i) (htan i) (hA i).1 (hA i).2.1 (hA i).2.2
  · obtain ⟨P, ⟨hPL, hPs⟩, hPu⟩ := htan i
    exact key O₂ O₁ (C i) (C (i + 1)) (B i) a (by rw [dist_comm]; exact hO) (hC i)
      ⟨P, ⟨hPL, by linarith⟩, fun q hq => hPu q ⟨hq.1, by linarith [hq.2]⟩⟩
      (hB i).1 (hB i).2.1 (hB i).2.2
