import OMAStatements.S_mo_37363

namespace OMA.X_mo_37363

open MeasureTheory OMA.S_mo_37363

noncomputable def φ (x : ℝ) : ℝ := 1 / (1 + |x|)

theorem φ_pos (x : ℝ) : 0 < φ x := by unfold φ; positivity

theorem φ_le_one (x : ℝ) : φ x ≤ 1 := by
  unfold φ
  rw [div_le_one (by positivity)]
  linarith [abs_nonneg x]

theorem φ_cont : Continuous φ := by
  unfold φ
  exact continuous_const.div (continuous_const.add continuous_abs) (fun x => by positivity)

noncomputable def F (x : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 - φ x else if n = 1 then φ x else 0

noncomputable def G (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem tsum_two (h : ℕ → ℝ) (hz : ∀ n, 2 ≤ n → h n = 0) : ∑' n, h n = h 0 + h 1 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    exact hz n hn

theorem φ_int (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable φ μ := by
  refine (integrable_const (1 : ℝ)).mono' φ_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (φ_pos x)]
  exact φ_le_one x

theorem cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cost G F μ = 2 * ∫ x, φ x ∂μ := by
  have hI : 0 ≤ ∫ x, φ x ∂μ := integral_nonneg fun x => (φ_pos x).le
  unfold cost mixed
  rw [tsum_two]
  · have h0 : (fun x => F x 0) = fun x => 1 - φ x := by funext x; simp [F]
    have h1 : (fun x => F x 1) = φ := by funext x; simp [F]
    simp only [h0, h1, G]
    rw [integral_sub (integrable_const 1) (φ_int μ)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [if_pos, one_ne_zero, if_false]
    rw [show (1 : ℝ) - (1 - ∫ x, φ x ∂μ) = ∫ x, φ x ∂μ by ring, zero_sub, abs_neg,
      abs_of_nonneg hI]
    ring
  · intro n hn
    have : (fun x => F x n) = fun _ => 0 := by
      funext x; unfold F; rw [if_neg (by omega), if_neg (by omega)]
    simp only [this, integral_zero, G]
    rw [if_neg (by omega)]
    simp

end OMA.X_mo_37363

open OMA.X_mo_37363 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro h
  have hG : OMA.S_mo_37363.IsProbSeq G := by
    refine ⟨fun n => by unfold G; split_ifs <;> norm_num, ?_⟩
    rw [tsum_two]
    · simp [G]
    · intro n hn; unfold G; rw [if_neg (by omega)]
  have hF : ∀ x, OMA.S_mo_37363.IsProbSeq (F x) := by
    intro x
    refine ⟨fun n => ?_, ?_⟩
    · unfold F
      split_ifs
      · linarith [φ_le_one x]
      · exact (φ_pos x).le
      · exact le_refl _
    · rw [tsum_two]
      · simp [F]
      · intro n hn; unfold F; rw [if_neg (by omega), if_neg (by omega)]
  have hC : ∀ n, Continuous (fun x => F x n) := by
    intro n
    unfold F
    split_ifs
    · exact continuous_const.sub φ_cont
    · exact φ_cont
    · exact continuous_const
  obtain ⟨μ, hμ, _, hmin⟩ := h G F hG hF hC
  have hIpos : 0 < ∫ x, φ x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (φ_pos x).le) (φ_int μ)]
    have : Function.support φ = Set.univ := by
      ext x; simp [(φ_pos x).ne']
    rw [this, measure_univ]
    exact one_pos
  set I := ∫ x, φ x ∂μ with hIdef
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / I)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  let ν : Measure ℝ := volume.restrict (Set.Icc (R : ℝ) (R + 1))
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hνac : ν ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have h1 := hmin ν hν hνac
  rw [cost_eq μ, cost_eq ν] at h1
  have hbound : ∫ x, φ x ∂ν ≤ 1 / (1 + R) := by
    have hle : ∫ x in Set.Icc (R : ℝ) (R + 1), φ x ≤
        ∫ _x in Set.Icc (R : ℝ) (R + 1), (1 / (1 + (R : ℝ))) := by
      apply setIntegral_mono_on (φ_int ν) (integrable_const _) measurableSet_Icc
      intro x hx
      unfold φ
      apply one_div_le_one_div_of_le (by positivity)
      have : (R : ℝ) ≤ |x| := hx.1.trans (le_abs_self x)
      linarith
    have e : ∫ _x in Set.Icc (R : ℝ) (R + 1), (1 / (1 + (R : ℝ))) = 1 / (1 + R) := by
      simp [Real.volume_Icc]
    rw [e] at hle
    exact hle
  have hRI : 1 < (R : ℝ) * I := by
    have := (div_lt_iff₀ hIpos).mp hR
    linarith
  have hlt : 1 / (1 + (R : ℝ)) < I := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
