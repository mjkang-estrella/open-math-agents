import OMAStatements.S_mo_501476
import Mathlib

open MeasureTheory Set Real
open scoped Pointwise

namespace OMA.S_mo_501476

private lemma gammaRatio_pos {d : ℝ} (hd : 2 ≤ d) : 0 < gammaRatio d := by
  unfold gammaRatio
  have hd0 : 0 < d := by linarith
  have hden : 0 < 2 * d - 2 := by linarith
  have hnum : 0 < 2 * d - 1 := by linarith
  exact div_pos (Gamma_pos_of_pos (div_pos hnum hden)) (Gamma_pos_of_pos (by positivity))

private lemma normalization_pos {d : ℝ} (hd : 2 ≤ d) : 0 < normalization d := by
  have hg := gammaRatio_pos hd
  have hd0 : 0 < d := by linarith
  unfold normalization
  positivity

private lemma ballVolume_pos {d : ℝ} (hd : 0 ≤ d) : 0 < ballVolume d := by
  have h : 0 < Gamma (d / 2 + 1) := Gamma_pos_of_pos (by linarith)
  unfold ballVolume
  positivity

private lemma cutoff_pos {d m : ℝ} (hd : 2 ≤ d) (hm : 0 < m) :
    0 < cutoff d m := by
  have hc := normalization_pos hd
  unfold cutoff
  positivity

private lemma cutoff_rpow {d m : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (e : ℝ) :
    cutoff d m ^ e =
      normalization d ^ (-(1 / d) * e) * m ^ ((1 / d) * e) := by
  have hc := normalization_pos hd
  unfold cutoff
  rw [mul_rpow (rpow_nonneg hc.le _) (rpow_nonneg hm.le _),
    ← rpow_mul hc.le, ← rpow_mul hm.le]

private lemma cutoff_pow_pred {d m : ℝ} (hd : 2 ≤ d) (hm : 0 < m) :
    cutoff d m ^ (d - 1) = coefficient d m := by
  have hd0 : d ≠ 0 := by linarith
  rw [cutoff_rpow hd hm, coefficient]
  congr 1
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp

private lemma cutoff_pow_dim {d m : ℝ} (hd : 2 ≤ d) (hm : 0 < m) :
    cutoff d m ^ d * normalization d = m := by
  have hd0 : d ≠ 0 := by linarith
  have hc := normalization_pos hd
  rw [cutoff_rpow hd hm, show -(1 / d) * d = -1 by field_simp,
    one_div_mul_cancel hd0, rpow_one, rpow_neg_one]
  field_simp

private lemma dimension {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (Space n) = n := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  omega

private lemma continuous_radialPower (n : ℕ) : Continuous (radialPower n) := by
  unfold radialPower
  fun_prop (disch := positivity)

private lemma radialPower_nonneg (n : ℕ) (x : Space n) : 0 ≤ radialPower n x := by
  unfold radialPower
  positivity

private lemma radialPower_pos (n : ℕ) {x : Space n} (hx : 0 < x.1) :
    0 < radialPower n x := by
  unfold radialPower
  positivity

private lemma measurable_kernel (n : ℕ) : Measurable (kernel n) :=
  measurable_fst.div (continuous_radialPower n).measurable

-- Dilation acts on the superlevel sets of the homogeneous kernel.
private def levelSet (n : ℕ) (y : ℝ) : Set (Space n) := {x | y < kernel n x}

private lemma measurableSet_levelSet (n : ℕ) (y : ℝ) : MeasurableSet (levelSet n y) :=
  measurableSet_lt measurable_const (measurable_kernel n)

private lemma mem_levelSet_iff {n : ℕ} {y : ℝ} (hy : 0 < y) (x : Space n) :
    x ∈ levelSet n y ↔ y * radialPower n x < x.1 := by
  change y < x.1 / radialPower n x ↔ _
  rcases (radialPower_nonneg n x).eq_or_lt with hr | hr
  · rw [← hr, div_zero, mul_zero]
    have hx : ¬ 0 < x.1 := fun h ↦ (radialPower_pos n h).ne' hr.symm
    exact iff_of_false (not_lt_of_ge hy.le) hx
  · exact lt_div_iff₀ hr

private lemma radialPower_smul (n : ℕ) {s : ℝ} (hs : 0 < s) (x : Space n) :
    radialPower n (s • x) = s ^ n * radialPower n x := by
  unfold radialPower
  change ((s * x.1) ^ 2 + ‖s • x.2‖ ^ 2) ^ ((n : ℝ) / 2) = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    show (s * x.1) ^ 2 + (s * ‖x.2‖) ^ 2 =
      s ^ 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2) by ring,
    mul_rpow (sq_nonneg _) (by positivity),
    ← rpow_natCast s 2, ← rpow_mul hs.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = n by ring, rpow_natCast]

private lemma kernel_smul (n : ℕ) {s : ℝ} (hs : 0 < s) (x : Space n) :
    kernel n (s • x) = s ^ (1 - (n : ℝ)) * kernel n x := by
  rw [kernel, radialPower_smul n hs, kernel, rpow_sub hs, rpow_one, rpow_natCast]
  change s * x.1 / (s ^ n * radialPower n x) = _
  exact (div_mul_div_comm _ _ _ _).symm

private lemma levelSet_smul (n : ℕ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    s • levelSet n y = levelSet n (s ^ (1 - (n : ℝ)) * y) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change s ^ (1 - (n : ℝ)) * y < kernel n (s • z)
    rw [kernel_smul n hs]
    exact mul_lt_mul_of_pos_left hz (rpow_pos_of_pos hs _)
  · intro hx
    let z : Space n := s⁻¹ • x
    have hzx : s • z = x := by simp [z, smul_smul, hs.ne']
    refine ⟨z, ?_, hzx⟩
    change y < kernel n z
    change s ^ (1 - (n : ℝ)) * y < kernel n x at hx
    rw [← hzx, kernel_smul n hs] at hx
    exact lt_of_mul_lt_mul_left hx (rpow_nonneg hs.le _)

private lemma unit_level_coord {n : ℕ} (hn : 2 ≤ n) {x : Space n}
    (hx : x ∈ levelSet n 1) : x.1 ∈ Ioo (0 : ℝ) 1 := by
  have hrad : radialPower n x < x.1 := by
    simpa only [one_mul] using (mem_levelSet_iff zero_lt_one x).mp hx
  have hxpos := (radialPower_nonneg n x).trans_lt hrad
  have hd : 0 ≤ (n : ℝ) / 2 := by positivity
  have hpow : x.1 ^ n ≤ radialPower n x := by
    have h := rpow_le_rpow (sq_nonneg x.1)
      (le_add_of_nonneg_right (sq_nonneg ‖x.2‖)) hd
    rw [← rpow_natCast x.1 2, ← rpow_mul hxpos.le] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [show (2 : ℝ) * ((n : ℝ) / 2) = n by ring, rpow_natCast] at h
    simpa only [radialPower, rpow_ofNat] using h
  refine ⟨hxpos, lt_of_not_ge fun hge ↦ ?_⟩
  have hle : x.1 ≤ x.1 ^ n := by
    simpa only [pow_one] using (pow_le_pow_right₀ hge (by omega : 1 ≤ n))
  exact (not_lt_of_ge (hle.trans hpow)) hrad

private lemma symmetrizedSet_eq_smul {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) :
    symmetrizedSet n m = cutoff n m • levelSet n 1 := by
  have hd : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  let R := cutoff n m
  have hR : 0 < R := cutoff_pos hd hm
  have hA : R ^ ((n : ℝ) - 1) = coefficient n m := cutoff_pow_pred hd hm
  have hinv : R ^ (1 - (n : ℝ)) = (coefficient n m)⁻¹ := by
    rw [show 1 - (n : ℝ) = -((n : ℝ) - 1) by ring, rpow_neg hR.le, hA]
  have hApos : 0 < coefficient n m := hA ▸ rpow_pos_of_pos hR _
  have hlevel : R • levelSet n 1 = levelSet n (coefficient n m)⁻¹ := by
    rw [levelSet_smul n hR, mul_one, hinv]
  ext x
  constructor
  · intro hx
    rw [hlevel, mem_levelSet_iff (inv_pos.mpr hApos)]
    exact (inv_mul_lt_iff₀ hApos).2 (by simpa [mul_comm] using hx.1)
  · intro hx
    have hx' := hx
    rw [hlevel, mem_levelSet_iff (inv_pos.mpr hApos)] at hx'
    refine ⟨?_, ?_, ?_⟩
    · simpa [mul_comm] using (inv_mul_lt_iff₀ hApos).1 hx'
    · have hmul : 0 ≤ coefficient n m * x.1 :=
        ((radialPower_nonneg n x).trans_lt ((inv_mul_lt_iff₀ hApos).1 hx')).le
      exact nonneg_of_mul_nonneg_right hmul hApos
    · rcases hx with ⟨z, hz, rfl⟩
      change R * z.1 ≤ R
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (unit_level_coord hn hz).2.le hR.le


-- Beta integration evaluates the volume of the unit superlevel set.
private lemma beta_real {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (a - 1)) =
      Gamma b * Gamma a / Gamma (b + a) := by
  apply Complex.ofReal_injective
  have h := Complex.betaIntegral_eq_Gamma_mul_div (b : ℂ) (a : ℂ) (by simpa) (by simpa)
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  rw [← integral_complex_ofReal]
  have hgamma : (↑(Gamma b * Gamma a / Gamma (b + a)) : ℂ) =
      Complex.Gamma (b : ℂ) * Complex.Gamma (a : ℂ) / Complex.Gamma ((b : ℂ) + (a : ℂ)) := by
    rw [← Complex.ofReal_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.Gamma_ofReal]
  rw [hgamma, ← h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  rfl

private lemma image_rpow_unit {q : ℝ} (hq : 0 < q) :
    (fun t : ℝ ↦ t ^ q) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rpow_pos_of_pos hs.1 _, rpow_lt_one hs.1.le hs.2 hq⟩
  · intro ht
    refine ⟨t ^ q⁻¹, ⟨rpow_pos_of_pos ht.1 _, rpow_lt_one ht.1.le ht.2 (inv_pos.mpr hq)⟩, ?_⟩
    exact rpow_inv_rpow ht.1.le hq.ne'

private lemma integral_beta_substitution {q b a : ℝ} (hq : 0 < q) (hb : 0 < b) (ha : -1 < a) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (q * b - 1) * (1 - t ^ q) ^ a) =
      Gamma b * Gamma (a + 1) / Gamma (b + (a + 1)) / q := by
  let f : ℝ → ℝ := fun t ↦ t ^ (b - 1) * (1 - t) ^ a
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (f := fun t : ℝ ↦ t ^ q) (f' := fun t : ℝ ↦ q * t ^ (q - 1))
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht.1))).hasDerivWithinAt)
    ((strictMonoOn_rpow_Ici_of_exponent_pos hq).injOn.mono (fun _ ht ↦ ht.1.le)) f
  rw [image_rpow_unit hq] at hchange
  have hrewrite :
      (∫ t in Ioo (0 : ℝ) 1, |q * t ^ (q - 1)| • f (t ^ q)) =
        ∫ t in Ioo (0 : ℝ) 1, q * (t ^ (q * b - 1) * (1 - t ^ q) ^ a) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ht0 : 0 < t := ht.1
    dsimp [f]
    rw [abs_of_pos (mul_pos hq (rpow_pos_of_pos ht0 _)), ← rpow_mul ht0.le]
    calc
      q * t ^ (q - 1) * (t ^ (q * (b - 1)) * (1 - t ^ q) ^ a) =
          q * ((t ^ (q - 1) * t ^ (q * (b - 1))) * (1 - t ^ q) ^ a) := by ring
      _ = _ := by rw [← rpow_add ht0, show q - 1 + q * (b - 1) = q * b - 1 by ring]
  rw [hrewrite, integral_const_mul] at hchange
  have hbeta := beta_real hb (show 0 < a + 1 by linarith)
  rw [add_sub_cancel_right] at hbeta
  change (∫ t in Ioo (0 : ℝ) 1, f t) = _ at hbeta
  rw [hbeta] at hchange
  rw [hchange]
  field_simp

private noncomputable def sectionRadius (n : ℕ) (t : ℝ) : ℝ :=
  √(t ^ (2 / (n : ℝ)) - t ^ 2)

private lemma continuous_sectionRadius (n : ℕ) : Continuous (sectionRadius n) := by
  unfold sectionRadius
  fun_prop (disch := positivity)

private lemma sectionRadius_nonneg (n : ℕ) (t : ℝ) : 0 ≤ sectionRadius n t :=
  sqrt_nonneg _

private lemma sectionRadius_sq {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sectionRadius n t ^ 2 = t ^ (2 / (n : ℝ)) - t ^ 2 := by
  have hd : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd0 : 0 < (n : ℝ) := by linarith
  have he : 2 / (n : ℝ) ≤ 2 := (div_le_iff₀ hd0).2 (by linarith)
  have h : t ^ 2 ≤ t ^ (2 / (n : ℝ)) := by
    rw [← rpow_ofNat t 2]
    exact rpow_le_rpow_of_exponent_ge ht.1 ht.2.le he
  exact sq_sqrt (sub_nonneg.mpr h)

private lemma unit_section {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Prod.mk t ⁻¹' levelSet n 1 = Metric.ball 0 (sectionRadius n t) := by
  have hd : 0 < (n : ℝ) / 2 := by
    have : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ht0 : 0 < t := ht.1
  ext z
  change (t, z) ∈ levelSet n 1 ↔ _
  rw [mem_levelSet_iff zero_lt_one, one_mul, radialPower, mem_ball_zero_iff]
  change (t ^ 2 + ‖z‖ ^ 2) ^ ((n : ℝ) / 2) < t ↔ ‖z‖ < sectionRadius n t
  have hpow : (t ^ (2 / (n : ℝ))) ^ ((n : ℝ) / 2) = t := by
    rw [← rpow_mul ht0.le, show 2 / (n : ℝ) * ((n : ℝ) / 2) = 1 by
      have hd0 : (n : ℝ) ≠ 0 := by linarith
      field_simp, rpow_one]
  have hrad : (t ^ 2 + ‖z‖ ^ 2) ^ ((n : ℝ) / 2) < t ↔
      t ^ 2 + ‖z‖ ^ 2 < t ^ (2 / (n : ℝ)) := by
    calc
      _ ↔ (t ^ 2 + ‖z‖ ^ 2) ^ ((n : ℝ) / 2) <
          (t ^ (2 / (n : ℝ))) ^ ((n : ℝ) / 2) := by rw [hpow]
      _ ↔ _ := rpow_lt_rpow_iff (by positivity) (by positivity) hd
  rw [hrad]
  rw [← sq_lt_sq₀ (norm_nonneg z) (sectionRadius_nonneg n t), sectionRadius_sq hn ht]
  constructor <;> intro h <;> linarith

private lemma volume_unit_level_eq_integral {n : ℕ} (hn : 2 ≤ n) :
    volume (levelSet n 1) =
      ENNReal.ofReal (ballVolume ((n - 1 : ℕ) : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1, sectionRadius n t ^ (n - 1)) := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let B := ballVolume ((n - 1 : ℕ) : ℝ)
  have hB : 0 ≤ B := (ballVolume_pos (by positivity)).le
  have hfun : Continuous (fun t : ℝ ↦ B * sectionRadius n t ^ (n - 1)) :=
    continuous_const.mul ((continuous_sectionRadius n).pow _)
  have hint : IntegrableOn (fun t : ℝ ↦ B * sectionRadius n t ^ (n - 1)) (Ioo 0 1) :=
    (hfun.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hnn : ∀ t : ℝ, 0 ≤ B * sectionRadius n t ^ (n - 1) :=
    fun t ↦ mul_nonneg hB (pow_nonneg (sectionRadius_nonneg n t) _)
  change (volume.prod volume) (levelSet n 1) = _
  rw [Measure.prod_apply (measurableSet_levelSet n 1), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ht, unit_section hn t ht, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (sectionRadius_nonneg n t), ← ENNReal.ofReal_mul (pow_nonneg (sectionRadius_nonneg n t) _)]
    congr 1
    rw [mul_comm]
    congr 1
    unfold B ballVolume
    rw [sqrt_eq_rpow, ← rpow_mul_natCast pi_pos.le]
    congr 2
    ring
  · rw [indicator_of_notMem ht, show Prod.mk t ⁻¹' levelSet n 1 = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ht (unit_level_coord hn hz), measure_empty]


private lemma sectionRadius_pow {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sectionRadius n t ^ (n - 1) =
      t ^ (((n : ℝ) - 1) / n) * (1 - t ^ (2 - 2 / (n : ℝ))) ^ (((n : ℝ) - 1) / 2) := by
  let d : ℝ := n
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have ht0 : 0 < t := ht.1
  have hk : ((n - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hq : 0 < 2 - 2 / d := by
    have h : 2 / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
    linarith
  have hb : 0 ≤ 1 - t ^ (2 - 2 / d) := sub_nonneg.mpr (rpow_lt_one ht0.le ht.2 hq).le
  have hf : t ^ (2 / d) - t ^ 2 = t ^ (2 / d) * (1 - t ^ (2 - 2 / d)) := by
    rw [mul_sub, mul_one, ← rpow_add ht0, show 2 / d + (2 - 2 / d) = 2 by ring, rpow_ofNat]
  unfold sectionRadius
  change (√(t ^ (2 / d) - t ^ 2)) ^ (n - 1) = _
  rw [hf, sqrt_eq_rpow, ← rpow_mul_natCast (mul_nonneg (by positivity) hb), hk,
    show 1 / 2 * (d - 1) = (d - 1) / 2 by ring,
    mul_rpow (rpow_nonneg ht0.le _) hb, ← rpow_mul ht0.le]
  congr 2
  ring

private lemma volume_unit_level {n : ℕ} (hn : 2 ≤ n) :
    volume (levelSet n 1) = ENNReal.ofReal (normalization n) := by
  let d : ℝ := n
  let a : ℝ := (d - 1) / 2
  let b : ℝ := (2 * d - 1) / (2 * d - 2)
  let P : ℝ := d ^ 2 / (2 * d - 2)
  let q : ℝ := 2 - 2 / d
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hden : 0 < 2 * d - 2 := by linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := div_pos (by linarith) hden
  have hP : 0 < P := by dsimp [P]; positivity
  have hq : 0 < q := by
    have h : 2 / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
    dsimp [q]
    linarith
  have hpred : d - 1 ≠ 0 := by linarith
  have hsum : b + a = P := by
    dsimp [b, a, P]
    field_simp
    ring
  have hproduct : q * P = d := by
    dsimp [q, P]
    field_simp [hpred]
  have hexp : q * b - 1 = (d - 1) / d := by
    dsimp [q, b]
    field_simp [hpred]
    ring
  have hk : ((n - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsections : (∫ t in Ioo (0 : ℝ) 1, sectionRadius n t ^ (n - 1)) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (q * b - 1) * (1 - t ^ q) ^ a := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [hexp]
    exact sectionRadius_pow hn ht
  rw [volume_unit_level_eq_integral hn, hsections,
    integral_beta_substitution hq hb (by linarith), hk]
  congr 1
  change (π ^ a / Gamma (a + 1)) * (Gamma b * Gamma (a + 1) / Gamma (b + (a + 1)) / q) =
    π ^ a * (Gamma b / Gamma P) / d
  have hGamma := Gamma_pos_of_pos (show 0 < a + 1 by linarith)
  have hGammaP := Gamma_pos_of_pos hP
  rw [← add_assoc, hsum, Gamma_add_one hP.ne', ← hproduct]
  field_simp

private lemma volume_smul_space {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (U : Set (Space n)) :
    volume (s • U) = ENNReal.ofReal (s ^ n) * volume U := by
  rw [Measure.volume_eq_prod]
  rw [Measure.addHaar_smul_of_nonneg _ hs, dimension hn]

private lemma volume_symmetrizedSet {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) :
    volume (symmetrizedSet n m) = ENNReal.ofReal m := by
  have hd : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR := cutoff_pos hd hm
  rw [symmetrizedSet_eq_smul hn hm, volume_smul_space hn hR.le, volume_unit_level hn,
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _), ← rpow_natCast, cutoff_pow_dim hd hm]


private lemma volume_level {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    volume (levelSet n y) = ENNReal.ofReal (normalization n * y ^ (-(n : ℝ) / (n - 1 : ℝ))) := by
  let d : ℝ := n
  let s : ℝ := y ^ (1 / (1 - d))
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hn
  have hden : 1 - d ≠ 0 := by linarith
  have hs : 0 < s := rpow_pos_of_pos hy _
  have hscale : s ^ (1 - d) = y := by
    dsimp [s]
    rw [← rpow_mul hy.le, one_div_mul_cancel hden, rpow_one]
  have hset : s • levelSet n 1 = levelSet n y := by
    rw [levelSet_smul n hs, mul_one, hscale]
  rw [← hset, volume_smul_space hn hs.le, volume_unit_level hn,
    ← ENNReal.ofReal_mul (pow_nonneg hs.le _), mul_comm]
  have hpow : s ^ n = y ^ (-d / (d - 1)) := by
    dsimp only [s]
    rw [← rpow_mul_natCast hy.le]
    congr 1
    change 1 / (1 - d) * d = -d / (d - 1)
    rw [show 1 - d = -(d - 1) by ring, div_neg]
    ring
  rw [hpow]

-- On the unit superlevel set, the distribution is constant up to level one.
-- Above level one, it decays by the scaling law for volume.
private lemma lintegral_levelUnit {n : ℕ} (hn : 2 ≤ n) :
    (∫⁻ x in levelSet n 1, ENNReal.ofReal (kernel n x)) =
      ENNReal.ofReal ((n : ℝ) * normalization n) := by
  let c := normalization n
  let U := levelSet n 1
  let μ : Measure (Space n) := volume.restrict U
  let d : ℝ := n
  let e := -d / (d - 1)
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hn
  have hc : 0 < c := normalization_pos hd
  have hd1 : 0 < d - 1 := by linarith
  have he : e < -1 := by
    apply (div_lt_iff₀ hd1).2
    linarith
  have hnonneg : 0 ≤ᵐ[μ] kernel n := by
    apply (ae_restrict_iff' (measurableSet_levelSet n 1)).2
    exact Filter.Eventually.of_forall (fun _ hx ↦ zero_le_one.trans (le_of_lt hx))
  change (∫⁻ x, ENNReal.ofReal (kernel n x) ∂μ) = _
  rw [lintegral_eq_lintegral_meas_lt μ hnonneg (measurable_kernel n).aemeasurable]
  have hrestrict (y : ℝ) : μ (levelSet n y) = volume (levelSet n (max y 1)) := by
    rw [Measure.restrict_apply (measurableSet_levelSet n y)]
    congr 1
    ext x
    change (y < kernel n x ∧ 1 < kernel n x) ↔ max y 1 < kernel n x
    exact max_lt_iff.symm
  change (∫⁻ y in Ioi (0 : ℝ), μ (levelSet n y)) = ENNReal.ofReal (d * c)
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hsplit, lintegral_union measurableSet_Ioi]
  swap
  · exact disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy
  have hsmall : (∫⁻ y in Ioc (0 : ℝ) 1, μ (levelSet n y)) = ENNReal.ofReal c := by
    calc
      _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal c := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro y hy
        dsimp only
        rw [hrestrict, max_eq_right hy.2, volume_unit_level hn]
      _ = _ := by simp
  have htail_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun y : ℝ ↦ c * y ^ e) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall fun _ hy ↦
      mul_nonneg hc.le (rpow_nonneg (zero_le_one.trans (le_of_lt hy)) _)
  have htail_int : IntegrableOn (fun y : ℝ ↦ c * y ^ e) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul c
  have hlarge : (∫⁻ y in Ioi (1 : ℝ), μ (levelSet n y)) = ENNReal.ofReal ((d - 1) * c) := by
    calc
      _ = ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (c * y ^ e) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only
        rw [hrestrict, max_eq_left hy.le, volume_level hn (zero_lt_one.trans hy)]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal htail_int htail_nonneg,
          integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, one_rpow]
        congr 1
        have he' : e + 1 = -1 / (d - 1) := by
          dsimp [e]
          field_simp
          ring
        rw [he']
        field_simp
  rw [hsmall, hlarge, ← ENNReal.ofReal_add hc.le (mul_nonneg hd1.le hc.le)]
  congr 1
  ring

private lemma integral_levelUnit {n : ℕ} (hn : 2 ≤ n) :
    (∫ x in levelSet n 1, kernel n x) = (n : ℝ) * normalization n := by
  have hd : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc := normalization_pos hd
  have hnonneg : 0 ≤ᵐ[volume.restrict (levelSet n 1)] kernel n := by
    apply (ae_restrict_iff' (measurableSet_levelSet n 1)).2
    exact Filter.Eventually.of_forall (fun _ hx ↦ zero_le_one.trans (le_of_lt hx))
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg (measurable_kernel n).aestronglyMeasurable,
    lintegral_levelUnit hn, ENNReal.toReal_ofReal (by positivity : 0 ≤ (n : ℝ) * normalization n)]


private lemma integral_smul_levelUnit {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    (∫ x in s • levelSet n 1, kernel n x) = s * ((n : ℝ) * normalization n) := by
  let U := levelSet n 1
  let f := (s • U).indicator (kernel n)
  have hU := measurableSet_levelSet n 1
  have hS : MeasurableSet (s • U) := by
    rw [show s • U = levelSet n (s ^ (1 - (n : ℝ)) * 1) from levelSet_smul n hs 1]
    exact measurableSet_levelSet _ _
  have hcomp (x : Space n) :
      f (s • x) = s ^ (1 - (n : ℝ)) * U.indicator (kernel n) x := by
    have hmem : s • x ∈ s • U ↔ x ∈ U := by
      constructor
      · rintro ⟨z, hz, he⟩
        have hz' := congrArg (fun p : Space n ↦ s⁻¹ • p) he
        have : z = x := by simpa [smul_smul, hs.ne'] using hz'
        exact this ▸ hz
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    change (s • U).indicator (kernel n) (s • x) = _
    by_cases hx : x ∈ U
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, kernel_smul n hs]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx, mul_zero]
  let μ := (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))
  have h := Measure.integral_comp_smul_of_nonneg μ f s (hR := hs.le)
  change (∫ x, f (s • x)) = (s ^ Module.finrank ℝ (Space n))⁻¹ • ∫ x, f x at h
  simp_rw [hcomp] at h
  rw [integral_const_mul, integral_indicator hU, integral_levelUnit hn,
    dimension hn, smul_eq_mul] at h
  change _ = (s ^ n)⁻¹ * ∫ x, (s • U).indicator (kernel n) x at h
  rw [integral_indicator hS] at h
  have hp : s ^ n * s ^ (1 - (n : ℝ)) = s := by
    rw [← rpow_natCast, ← rpow_add hs,
      show (n : ℝ) + (1 - (n : ℝ)) = 1 by ring, rpow_one]
  calc
    _ = s ^ n * ((s ^ n)⁻¹ * ∫ x in s • U, kernel n x) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
    _ = _ := by rw [← h, ← mul_assoc, hp]

private lemma cutoff_normalization_eq_value {d m : ℝ} (hd : 2 ≤ d) :
    cutoff d m * normalization d / ballVolume d = value d m := by
  let c := normalization d
  let g := gammaRatio d
  let e := 1 - 1 / d
  let a := (d - 1) / 2
  have hc : 0 < c := normalization_pos hd
  have hg : 0 < g := gammaRatio_pos hd
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d / 2 := by positivity
  have hpi := pi_pos
  have hpow : c ^ (-(1 / d)) * c = c ^ e := by
    calc
      _ = c ^ (-(1 / d)) * c ^ (1 : ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hc, show -(1 / d) + 1 = e by dsimp [e]; ring]
  have hcut : cutoff d m * c = c ^ e * m ^ (1 / d) := by
    change c ^ (-(1 / d)) * m ^ (1 / d) * c = _
    rw [mul_right_comm, hpow]
  have hcform : c ^ e = π ^ (a * e) * g ^ e / d ^ e := by
    change (π ^ a * g / d) ^ e = _
    rw [div_rpow (by positivity) hd0.le, mul_rpow (by positivity) hg.le, ← rpow_mul pi_pos.le]
  have hpi_exp : π ^ (a * e) / π ^ (d / 2) = (π ^ (1 - 1 / (2 * d)))⁻¹ := by
    rw [← rpow_sub pi_pos, ← rpow_neg pi_pos.le]
    congr 1
    dsimp [a, e]
    field_simp
    ring
  have hd_exp : d / d ^ e = d ^ (1 / d) := by
    calc
      d / d ^ e = d ^ (1 : ℝ) / d ^ e := by rw [rpow_one]
      _ = _ := by rw [← rpow_sub hd0, show 1 - e = 1 / d by dsimp [e]; ring]
  change cutoff d m * c / ballVolume d = value d m
  rw [hcut, hcform, ballVolume, Gamma_add_one hd2.ne']
  calc
    _ = Gamma (d / 2) * (d / d ^ e) / 2 *
          (π ^ (a * e) / π ^ (d / 2)) * g ^ e * m ^ (1 / d) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ = _ := by
      rw [hpi_exp, hd_exp]
      unfold value
      dsimp [g, e]
      ring

private lemma value_two (m : ℝ) :
    value 2 m = √m / (2 * √π) := by
  have hratio : gammaRatio 2 = √π / 2 := by
    unfold gammaRatio
    norm_num [Gamma_two]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have hc : normalization 2 = π / 4 := by
    unfold normalization
    rw [hratio]
    norm_num
    rw [← sqrt_eq_rpow, show √π * (√π / 2) / 2 = (√π)^2 / 4 by ring,
      sq_sqrt pi_pos.le]
  have hB : ballVolume 2 = π := by
    norm_num [ballVolume, Gamma_two]
  have hsqrt : √(4 : ℝ) = 2 := by
    calc
      √(4 : ℝ) = √((2 : ℝ) ^ 2) := by norm_num
      _ = _ := sqrt_sq (by norm_num)
  rw [← cutoff_normalization_eq_value le_rfl, cutoff, hc, hB]
  norm_num
  rw [rpow_neg (by positivity), ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    sqrt_div pi_pos.le, hsqrt]
  field_simp
  ring

private theorem main_proof (n : ℕ) (hn : 2 ≤ n) (m : ℝ) (hm : 0 < m) :
    (1 / ((n : ℝ) * ballVolume n)) * (∫ x in symmetrizedSet n m, kernel n x) = value n m ∧
      volume (symmetrizedSet n m) = ENNReal.ofReal m ∧
      (n = 2 → value n m = Real.sqrt m / (2 * Real.sqrt Real.pi)) := by
  have hd : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd0 : (n : ℝ) ≠ 0 := by linarith
  have hB := ballVolume_pos (show 0 ≤ (n : ℝ) by positivity)
  refine ⟨?_, volume_symmetrizedSet hn hm, ?_⟩
  · rw [symmetrizedSet_eq_smul hn hm, integral_smul_levelUnit hn (cutoff_pos hd hm),
      ← cutoff_normalization_eq_value hd]
    field_simp
  · rintro rfl
    exact value_two m

end OMA.S_mo_501476

theorem OMA.solution : type_of% @OMA.S_mo_501476.main := OMA.S_mo_501476.main_proof
