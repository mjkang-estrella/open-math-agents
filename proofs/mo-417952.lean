import OMAStatements.S_mo_417952

open Complex Filter Set Topology
open scoped BigOperators ComplexConjugate

namespace OMA.S_mo_417952

noncomputable section

private theorem disk_norm {w : ℂ} (hw : w ∈ disk) : ‖w‖ < 1 := by
  simpa [disk, Metric.mem_ball, dist_zero_right] using hw

private def bundle (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f disk)
    (hb : ∃ C : ℝ, ∀ w ∈ disk, ‖f w‖ ≤ C) : boundedHolomorphic :=
  ⟨fun w => f w, ⟨f, ⟨hf, hb⟩, rfl⟩⟩

private theorem char_re_nonneg (φ : boundedHolomorphic →ₐ[ℂ] ℂ)
    (f : boundedHolomorphic) (hf : ∀ w : disk, 0 ≤ (f.val w).re) : 0 ≤ (φ f).re := by
  by_contra! h
  obtain ⟨g, ⟨hg, _⟩, hfg⟩ := f.property
  have he (w : disk) : g w = f.val w := congrFun hfg w
  let c := φ f
  have hbound (w : ℂ) (hw : w ∈ disk) : -c.re ≤ ‖g w - c‖ := by
    have hh := hf ⟨w, hw⟩
    change 0 ≤ (f.val ⟨w, hw⟩).re at hh
    rw [← he] at hh
    have hnorm := Complex.re_le_norm (g w - c)
    rw [sub_re] at hnorm
    linarith
  have hne (w : ℂ) (hw : w ∈ disk) : g w - c ≠ 0 := by
    intro heq
    have hle := hbound w hw
    rw [heq, norm_zero] at hle
    change (φ f).re < 0 at h
    change -(φ f).re ≤ 0 at hle
    linarith
  let inv := bundle (fun w => (g w - c)⁻¹)
    ((hg.sub (differentiableOn_const c)).inv hne)
    ⟨(-c.re)⁻¹, fun w hw => by
      rw [norm_inv]
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hne w hw)) (by change 0 < -(φ f).re; linarith)).2 (hbound w hw)⟩
  have hmul : (f - algebraMap ℂ boundedHolomorphic c) * inv = 1 := by
    apply Subtype.ext
    funext w
    change (f.val w - c) * (g w - c)⁻¹ = 1
    rw [← he]
    exact mul_inv_cancel₀ (hne w w.property)
  have hh := congrArg φ hmul
  simp [c] at hh

private def u (z w : ℂ) : ℂ := 1 - conj z * w

private theorem u_re {z : ℂ} (hz : ‖z‖ = 1) {w : ℂ} (hw : w ∈ disk) :
    0 < (u z w).re := by
  have h := Complex.re_le_norm (conj z * w)
  rw [norm_mul, Complex.norm_conj, hz, one_mul] at h
  have h' := disk_norm hw
  simpa [u, sub_re] using sub_pos.mpr (h.trans_lt h')

private theorem u_ne {z : ℂ} (hz : ‖z‖ = 1) {w : ℂ} (hw : w ∈ disk) :
    u z w ≠ 0 := by
  intro h
  have hh := u_re hz hw
  simp [h] at hh

private def scale (n : ℕ) : ℝ := 16 ^ n
private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
private theorem scale_succ (n : ℕ) : scale (n+1) = 16 * scale n := by
  rw [scale, pow_succ']; rfl

private def H (z : ℂ) (n : ℕ) (w : ℂ) : ℂ := (1 + (scale n : ℂ) * u z w)⁻¹
private def Q (z : ℂ) (n : ℕ) (w : ℂ) : ℂ := H z n w - H z (n+1) w

private theorem normSq_den (t : ℝ) (v : ℂ) :
    normSq (1 + (t : ℂ) * v) = 1 + 2*t*v.re + t^2 * normSq v := by
  simp only [normSq_apply, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, add_im, one_im, mul_im, zero_add]
  ring

private theorem den_norm {t : ℝ} (ht : 0 ≤ t) {v : ℂ} (hv : 0 ≤ v.re) :
    1 ≤ ‖1 + (t : ℂ) * v‖ ∧ t * ‖v‖ ≤ ‖1 + (t : ℂ) * v‖ := by
  have h := normSq_den t v
  simp only [normSq_eq_norm_sq] at h
  constructor
  · rw [← one_le_sq_iff₀ (norm_nonneg _)]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) hv,
      mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖)]
  · have hv' : 0 ≤ t * ‖v‖ := mul_nonneg ht (norm_nonneg _)
    rw [← sq_le_sq₀ hv' (norm_nonneg _)]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) hv]

private theorem H_ne_den {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) {w : ℂ} (hw : w ∈ disk) :
    1 + (scale n : ℂ) * u z w ≠ 0 := by
  have h := (den_norm (scale_pos n).le (u_re hz hw).le).1
  intro hzero
  simp [hzero] at h
  norm_num at h

private theorem H_diff {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : DifferentiableOn ℂ (H z n) disk :=
  ((differentiableOn_const _).add ((differentiableOn_const _).mul
    ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)))).inv
    (fun _ hw => H_ne_den hz n hw)

private theorem H_norm {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) {w : ℂ} (hw : w ∈ disk) :
    ‖H z n w‖ ≤ 1 ∧ ‖H z n w‖ ≤ (scale n * ‖u z w‖)⁻¹ := by
  obtain ⟨h1, h2⟩ := den_norm (scale_pos n).le (u_re hz hw).le
  simp only [H, norm_inv]
  have hn := norm_pos_iff.mpr (H_ne_den hz n hw)
  exact ⟨by simpa using (inv_le_inv₀ hn (by norm_num : (0 : ℝ) < 1)).2 h1,
    (inv_le_inv₀ hn (mul_pos (scale_pos n) (norm_pos_iff.mpr (u_ne hz hw)))).2 h2⟩

private theorem H_re_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {v : ℂ}
    (hv : 0 ≤ v.re) : ((1 + (t : ℂ) * v)⁻¹).re ≤ ((1 + (s : ℂ) * v)⁻¹).re := by
  have hn (a : ℝ) (ha : 0 ≤ a) : 0 < normSq (1 + (a : ℂ) * v) := by
    rw [normSq_den]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha) hv
    have := mul_nonneg (sq_nonneg a) (normSq_nonneg v)
    linarith
  rw [inv_re, inv_re, div_le_div_iff₀ (hn t (hs.trans hst)) (hn s hs), normSq_den, normSq_den]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have he :
      (1 + s * v.re) * (1 + 2 * t * v.re + t ^ 2 * normSq v) -
      (1 + t * v.re) * (1 + 2 * s * v.re + s ^ 2 * normSq v) =
      (t-s) * (v.re + (s+t) * normSq v + (s*t) * v.re * normSq v) := by ring
  have ht := hs.trans hst
  apply sub_nonneg.mp
  rw [he]
  have := normSq_nonneg v
  positivity

private theorem Q_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) {w : ℂ} (hw : w ∈ disk) :
    0 ≤ (Q z n w).re := by
  simp only [Q, sub_re, sub_nonneg, H]
  refine H_re_mono (scale_pos n).le ?_ (u_re hz hw).le
  rw [scale_succ]
  linarith [scale_pos n]

private def b (n : ℕ) (r : ℝ) : ℝ := (1 + scale n * r)⁻¹

private theorem Q_norm_bound {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) {w : ℂ} (hw : w ∈ disk) :
    ‖Q z n w‖ ≤ 4 * (b n ‖u z w‖ - b (n+1) ‖u z w‖) := by
  let v := u z w
  let s := scale n
  let t := scale (n+1)
  have hs : 0 < s := scale_pos n
  have ht : 0 < t := scale_pos (n+1)
  have hst : 0 ≤ t - s := by
    dsimp [t, s]
    rw [scale_succ]
    linarith
  obtain ⟨h1, h2⟩ := den_norm hs.le (u_re hz hw).le
  obtain ⟨h3, h4⟩ := den_norm ht.le (u_re hz hw).le
  change 1 ≤ ‖1 + (s : ℂ) * v‖ at h1
  change s * ‖v‖ ≤ ‖1 + (s : ℂ) * v‖ at h2
  change 1 ≤ ‖1 + (t : ℂ) * v‖ at h3
  change t * ‖v‖ ≤ ‖1 + (t : ℂ) * v‖ at h4
  have hd1 : (1 + (s : ℂ) * v) ≠ 0 := H_ne_den hz n hw
  have hd2 : (1 + (t : ℂ) * v) ≠ 0 := H_ne_den hz (n+1) hw
  have hreal1 : 0 < 1 + s * ‖v‖ := by positivity
  have hreal2 : 0 < 1 + t * ‖v‖ := by positivity
  have hcomplex :
      (1 + (s : ℂ) * v)⁻¹ - (1 + (t : ℂ) * v)⁻¹ =
      ((↑(t-s) : ℂ) * v) / ((1 + (s : ℂ) * v) * (1 + (t : ℂ) * v)) := by
    rw [inv_sub_inv hd1 hd2]
    congr 1
    push_cast
    ring
  have hreal : (1 + s * ‖v‖)⁻¹ - (1 + t * ‖v‖)⁻¹ =
      ((t-s) * ‖v‖) / ((1 + s * ‖v‖) * (1 + t * ‖v‖)) := by
    field_simp [hreal1.ne', hreal2.ne']
    ring
  change ‖(1 + (s : ℂ) * v)⁻¹ - (1 + (t : ℂ) * v)⁻¹‖ ≤
    4 * ((1 + s * ‖v‖)⁻¹ - (1 + t * ‖v‖)⁻¹)
  rw [hcomplex, hreal, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hst, ← mul_div_assoc]
  have hds : 1 + s * ‖v‖ ≤ 2 * ‖1 + (s : ℂ) * v‖ := by linarith
  have hdt : 1 + t * ‖v‖ ≤ 2 * ‖1 + (t : ℂ) * v‖ := by linarith
  have hprod := mul_le_mul hds hdt hreal2.le (by positivity :
    0 ≤ 2 * ‖1 + (s : ℂ) * v‖)
  apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hd1) (norm_pos_iff.mpr hd2))
    (mul_pos hreal1 hreal2)).mpr
  have := mul_le_mul_of_nonneg_left hprod (mul_nonneg hst (norm_nonneg v))
  nlinarith only [this]

private theorem scale_inv (n : ℕ) : (scale n)⁻¹ = (1/16 : ℝ)^n := by
  simp [scale, inv_pow, one_div]

private theorem geom_summable : Summable (fun n : ℕ => (1/16 : ℝ)^n) :=
  summable_geometric_of_norm_lt_one (by norm_num)

private theorem Q_geom_bound {z : ℂ} (hz : ‖z‖ = 1) {w : ℂ} (hw : w ∈ disk)
    {r : ℝ} (hr : 0 < r) (hrw : r ≤ ‖u z w‖) (n : ℕ) :
    ‖Q z n w‖ ≤ (2 / r) * (1/16 : ℝ)^n := by
  have hden (m : ℕ) : ‖H z m w‖ ≤ r⁻¹ * (1/16 : ℝ)^m := calc
    ‖H z m w‖ ≤ (scale m * ‖u z w‖)⁻¹ := (H_norm hz m hw).2
    _ ≤ (scale m * r)⁻¹ :=
      (inv_le_inv₀ (mul_pos (scale_pos m) (hr.trans_le hrw))
        (mul_pos (scale_pos m) hr)).2 (mul_le_mul_of_nonneg_left hrw (scale_pos m).le)
    _ = r⁻¹ * (1/16 : ℝ)^m := by rw [mul_inv_rev, scale_inv]
  have hsucc : ‖H z (n+1) w‖ ≤ r⁻¹ * (1/16 : ℝ)^n := (hden (n+1)).trans (by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (by norm_num))
  simpa only [Q, ← add_mul, two_mul, div_eq_mul_inv] using
    (norm_sub_le (H z n w) (H z (n+1) w)).trans (add_le_add (hden n) hsucc)

private def term (z : ℂ) (A : Set ℕ) (n : ℕ) (w : ℂ) : ℂ := by
  classical
  exact if n ∈ A then Q z n w else 0

private theorem term_norm {z : ℂ} (A : Set ℕ) (n : ℕ) (w : ℂ) :
    ‖term z A n w‖ ≤ ‖Q z n w‖ := by
  classical
  by_cases h : n ∈ A <;> simp [term, h]

private theorem term_summable {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) {w : ℂ} (hw : w ∈ disk) :
    Summable (fun n => term z A n w) :=
  (geom_summable.mul_left (2 / ‖u z w‖)).of_norm_bounded
    (fun n => (term_norm A n w).trans
      (Q_geom_bound hz hw (norm_pos_iff.mpr (u_ne hz hw)) le_rfl n))

private def series (z : ℂ) (A : Set ℕ) (w : ℂ) : ℂ := ∑' n, term z A n w

private theorem series_diff {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) :
    DifferentiableOn ℂ (series z A) disk := by
  classical
  intro w hw
  let r := ‖u z w‖ / 2
  let V := disk ∩ {w | r < ‖u z w‖}
  have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const (by
    unfold u
    fun_prop))
  have hwV : w ∈ V := ⟨hw, by dsimp [r]; linarith [norm_pos_iff.mpr (u_ne hz hw)]⟩
  have hh : DifferentiableOn ℂ (series z A) V := by
    refine differentiableOn_tsum_of_summable_norm (geom_summable.mul_left (2/r)) ?_ hV ?_
    · intro n
      by_cases hn : n ∈ A
      · have he : term z A n = Q z n := funext fun x => by simp [term, hn]
        rw [he]
        exact ((H_diff hz n).sub (H_diff hz (n+1))).mono inter_subset_left
      · have he : term z A n = fun _ => 0 := funext fun x => by simp [term, hn]
        rw [he]
        exact differentiableOn_const 0
    · intro n x hx
      exact (term_norm A n x).trans (Q_geom_bound hz hx.1
        (half_pos (norm_pos_iff.mpr (u_ne hz hw))) (le_of_lt hx.2) n)
  exact (hh.differentiableAt (hV.mem_nhds hwV)).differentiableWithinAt

private theorem series_norm {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) {w : ℂ} (hw : w ∈ disk) :
    ‖series z A w‖ ≤ 4 := by
  apply le_of_tendsto ((term_summable hz A hw).hasSum.tendsto_sum_nat.norm)
  refine Eventually.of_forall fun N => ?_
  calc
    ‖∑ n ∈ Finset.range N, term z A n w‖ ≤ ∑ n ∈ Finset.range N, ‖term z A n w‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, 4 * (b n ‖u z w‖ - b (n+1) ‖u z w‖) :=
      Finset.sum_le_sum fun n _ => (term_norm A n w).trans (Q_norm_bound hz n hw)
    _ = 4 * (b 0 ‖u z w‖ - b N ‖u z w‖) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 4 := by
      have hN : 0 ≤ b N ‖u z w‖ := by unfold b; positivity [scale_pos N]
      have h0 : b 0 ‖u z w‖ ≤ 1 := by
        unfold b
        have hh : 1 ≤ 1 + scale 0 * ‖u z w‖ :=
          le_add_of_nonneg_right (mul_nonneg (scale_pos 0).le (norm_nonneg _))
        simpa using (inv_le_inv₀ (show 0 < 1 + scale 0 * ‖u z w‖ by positivity [scale_pos 0])
          (by norm_num : (0 : ℝ) < 1)).2 hh
      linarith

private def F {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) : boundedHolomorphic :=
  bundle (series z A) (series_diff hz A) ⟨4, fun _ => series_norm hz A⟩

private theorem term_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) (n : ℕ)
    {w : ℂ} (hw : w ∈ disk) : 0 ≤ (term z A n w).re := by
  classical
  by_cases hn : n ∈ A
  · simpa [term, hn] using Q_re_nonneg hz n hw
  · simp [term, hn]

private theorem series_lower {z : ℂ} (hz : ‖z‖ = 1) {A : Set ℕ} {n : ℕ} (hn : n ∈ A)
    {w : ℂ} (hw : w ∈ disk) : (Q z n w).re ≤ (series z A w).re := by
  classical
  have hs : HasSum (fun i => (term z A i w).re) (series z A w).re :=
    (term_summable hz A hw).hasSum.map Complex.reCLM Complex.continuous_re
  rw [← hs.tsum_eq]
  simpa [term, hn] using hs.summable.sum_le_tsum {n}
    (fun i _ => term_re_nonneg hz A i hw)

private theorem series_upper {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) {w : ℂ} (hw : w ∈ disk) :
    (series z A w).re ≤ 1 := by
  classical
  have hs : HasSum (fun i => (term z A i w).re) (series z A w).re :=
    (term_summable hz A hw).hasSum.map Complex.reCLM Complex.continuous_re
  apply le_of_tendsto hs.tendsto_sum_nat
  refine Eventually.of_forall fun N => ?_
  calc
    ∑ n ∈ Finset.range N, (term z A n w).re ≤ ∑ n ∈ Finset.range N, (Q z n w).re := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : n ∈ A
      · simp [term, hn]
      · simpa [term, hn] using Q_re_nonneg hz n hw
    _ = (H z 0 w).re - (H z N w).re := by
      simp only [Q, sub_re]
      exact Finset.sum_range_sub' (fun n => (H z n w).re) N
    _ ≤ 1 := by
      have h0 := (Complex.re_le_norm (H z 0 w)).trans (H_norm hz 0 hw).1
      have hN : 0 ≤ (H z N w).re := by
        rw [H, inv_re]
        apply div_nonneg _ (normSq_nonneg _)
        simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have hn := scale_pos N
        have hv := u_re hz hw
        positivity
      linarith

private def charConst (c : ℂ) : boundedHolomorphic := algebraMap ℂ _ c

private def HB {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : boundedHolomorphic :=
  bundle (H z n) (H_diff hz n) ⟨1, fun _ hw => (H_norm hz n hw).1⟩

private theorem HB_char {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ)
    (φ : boundedHolomorphic →ₐ[ℂ] ℂ) (hφ : φ coordinate = z) : φ (HB hz n) = 1 := by
  have hz' : conj z * z = 1 := by simp [Complex.conj_mul', hz]
  let d : boundedHolomorphic := 1 + charConst (scale n) * (1 - charConst (conj z) * coordinate)
  have hd : φ d = 1 := by simp [d, charConst, hφ, hz']
  have hm : d * HB hz n = 1 := by
    apply Subtype.ext
    funext w
    change (1 + (scale n : ℂ) * u z w) * (1 + (scale n : ℂ) * u z w)⁻¹ = 1
    exact mul_inv_cancel₀ (H_ne_den hz n w.property)
  have hh := congrArg φ hm
  simpa [hd] using hh

private theorem F_upper {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ)
    (φ : boundedHolomorphic →ₐ[ℂ] ℂ) : (φ (F hz A)).re ≤ 1 := by
  have h := char_re_nonneg φ (1 - F hz A) (fun w => by
    change 0 ≤ (1 - series z A w).re
    simpa [sub_re] using sub_nonneg.mpr (series_upper hz A w.property))
  simpa [sub_re] using h

private theorem F_add {z : ℂ} (hz : ‖z‖ = 1) (A B : Set ℕ) :
    F hz A + F hz B = F hz (A ∪ B) + F hz (A ∩ B) := by
  classical
  apply Subtype.ext
  funext w
  change series z A w + series z B w = series z (A ∪ B) w + series z (A ∩ B) w
  unfold series
  rw [← (term_summable hz A w.property).tsum_add (term_summable hz B w.property),
    ← (term_summable hz (A ∪ B) w.property).tsum_add (term_summable hz (A ∩ B) w.property)]
  apply tsum_congr
  intro n
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [term, ha, hb]

private theorem F_finite {z : ℂ} (hz : ‖z‖ = 1) {A : Set ℕ} (hA : A.Finite)
    (φ : boundedHolomorphic →ₐ[ℂ] ℂ) (hφ : φ coordinate = z) : φ (F hz A) = 0 := by
  classical
  have he : F hz A = ∑ n ∈ hA.toFinset, (HB hz n - HB hz (n+1)) := by
    apply Subtype.ext
    funext w
    change series z A w = (boundedHolomorphic.val (∑ n ∈ hA.toFinset, (HB hz n - HB hz (n+1))) : disk → ℂ) w
    rw [map_sum boundedHolomorphic.val, Finset.sum_apply]
    unfold series
    rw [tsum_eq_sum (s := hA.toFinset) (by
      intro n hn
      simp [term, show n ∉ A by simpa using hn])]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ∈ A := by simpa using hn
    simp only [term, hn', if_pos]
    rfl
  rw [he, map_sum]
  simp [HB_char hz _ φ hφ]

private def initialBits (a : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun k : Fin n => a k)

private def index (a : ℕ → Bool) (n : ℕ) : ℕ := Encodable.encode (initialBits a n)

private theorem initialBits_length (a : ℕ → Bool) (n : ℕ) : (initialBits a n).length = n := by
  simp [initialBits]

private theorem index_inj (a : ℕ → Bool) : Function.Injective (index a) := by
  intro m n h
  have hp : initialBits a m = initialBits a n := Encodable.encode_injective h
  simpa only [initialBits_length] using congrArg List.length hp

private def Abranch (a : ℕ → Bool) : Set ℕ := Set.range (index a)

private theorem branches_finite {a b : ℕ → Bool} (hab : a ≠ b) :
    (Abranch a ∩ Abranch b).Finite := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
    by_contra! he
    exact hab (funext he)
  apply ((Finset.range (k+1)).finite_toSet.image (index a)).subset
  rintro _ ⟨⟨m, rfl⟩, n, h⟩
  have hp : initialBits b n = initialBits a m := Encodable.encode_injective h
  have hmn : n = m := by simpa only [initialBits_length] using congrArg List.length hp
  subst n
  refine ⟨m, Finset.mem_range.mpr (by
    by_contra! hm
    apply hk
    have hh : k < (initialBits a m).length := by rw [initialBits_length]; omega
    have hh' : k < (initialBits b m).length := by simpa only [hp] using hh
    have he := congrArg (fun l : List Bool => l[k]?) hp.symm
    rw [List.getElem?_eq_getElem hh, List.getElem?_eq_getElem hh'] at he
    simpa [initialBits] using he), rfl⟩

private theorem one_sub_conj_mul {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    u z ((1 - (r : ℂ)) * z) = (r : ℂ) := by
  have h : conj z * z = 1 := by simp [Complex.conj_mul', hz]
  rw [u, mul_left_comm, h, mul_one, sub_sub_cancel]

private def radiusStep (n : ℕ) : ℝ := (4 * scale n)⁻¹

private theorem radiusStep_bounds (n : ℕ) : 0 < radiusStep n ∧ radiusStep n ≤ 1 := by
  have hn : 1 ≤ scale n := by unfold scale; exact one_le_pow₀ (by norm_num)
  constructor
  · unfold radiusStep
    positivity [scale_pos n]
  · unfold radiusStep
    simpa using (inv_le_inv₀ (show 0 < 4 * scale n by positivity [scale_pos n])
      (by norm_num : (0 : ℝ) < 1)).2 (show 1 ≤ 4 * scale n by linarith)

private def sample {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : disk :=
  ⟨(1 - (radiusStep n : ℂ)) * z, by
    rw [disk, Metric.mem_ball, dist_zero_right, norm_mul, hz, mul_one]
    have h : (0 : ℝ) ≤ 1 - radiusStep n := sub_nonneg.mpr (radiusStep_bounds n).2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
    linarith [(radiusStep_bounds n).1]⟩

private theorem sample_Q {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (Q z n (sample hz n)).re = 3 / 5 := by
  have ht : u z (sample hz n) = (radiusStep n : ℂ) := one_sub_conj_mul hz _
  have hn (k : ℕ) : H z k (sample hz n) =
      (((1 + scale k * radiusStep n)⁻¹ : ℝ) : ℂ) := by
    simp only [H, ht, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  have h1 : scale n * radiusStep n = 1/4 := by
    unfold radiusStep
    field_simp [(scale_pos n).ne']
  have h2 : scale (n+1) * radiusStep n = 4 := by rw [scale_succ, mul_assoc, h1]; norm_num
  simp only [Q, sub_re, hn, Complex.ofReal_re, h1, h2]
  norm_num

private theorem sample_tendsto {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n => ((sample hz n : disk) : ℂ)) atTop (𝓝 z) := by
  have h : Tendsto radiusStep atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/16) (by norm_num : (1/16 : ℝ) < 1)).const_mul ((4 : ℝ)⁻¹)
    have he : radiusStep = fun n => (4 : ℝ)⁻¹ * (1/16 : ℝ)^n := by
      funext n
      rw [radiusStep, mul_inv, scale_inv]
    simpa only [← he, mul_zero] using hh
  have hc : Tendsto (fun n => (radiusStep n : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
  have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa [sample] using (hone.sub hc).mul_const z

private theorem cluster_character (w : ℕ → disk) :
    ∃ (U : Ultrafilter ℕ) (φ : boundedHolomorphic →ₐ[ℂ] ℂ),
      ↑U ≤ (atTop : Filter ℕ) ∧
      ∀ f : boundedHolomorphic, Tendsto (fun n => f.val (w n)) (U : Filter ℕ) (𝓝 (φ f)) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (f : boundedHolomorphic) :
      ∃ l : ℂ, Tendsto (fun n => f.val (w n)) (U : Filter ℕ) (𝓝 l) := by
    obtain ⟨g, ⟨_, C, hC⟩, hfg⟩ := f.property
    let s (n : ℕ) : ℂ := f.val (w n)
    have hm : Metric.closedBall (0 : ℂ) C ∈ U.map s := by
      rw [← Ultrafilter.mem_coe, Ultrafilter.coe_map]
      change ∀ᶠ n : ℕ in (U : Filter ℕ), s n ∈ Metric.closedBall (0 : ℂ) C
      exact Eventually.of_forall fun n => by
        have he : g (w n) = f.val (w n) := congrFun hfg (w n)
        simpa [s, Metric.mem_closedBall, dist_zero_right, ← he] using hC (w n) (w n).property
    obtain ⟨l, _, hl⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' _ hm
    exact ⟨l, by rwa [Ultrafilter.coe_map] at hl⟩
  choose L hL using hlim
  let φ : boundedHolomorphic →ₐ[ℂ] ℂ :=
    { toFun := L
      map_one' := tendsto_nhds_unique (hL 1) tendsto_const_nhds
      map_zero' := tendsto_nhds_unique (hL 0) tendsto_const_nhds
      map_mul' := fun f g => tendsto_nhds_unique (hL (f*g)) ((hL f).mul (hL g))
      map_add' := fun f g => tendsto_nhds_unique (hL (f+g)) ((hL f).add (hL g))
      commutes' := fun c => tendsto_nhds_unique (hL (charConst c)) tendsto_const_nhds }
  exact ⟨U, φ, Ultrafilter.of_le _, hL⟩

private def fiberOpen {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) : Set (fiber z) :=
  {φ | (1/2 : ℝ) < (φ.val (F hz A)).re}

private theorem fiberOpen_nonempty {z : ℂ} (hz : ‖z‖ = 1) (a : ℕ → Bool) :
    (fiberOpen hz (Abranch a)).Nonempty := by
  let A := Abranch a
  obtain ⟨U, φ, hU, hφ⟩ := cluster_character (fun n => sample hz (index a n))
  have hzφ : φ coordinate = z :=
    tendsto_nhds_unique (hφ coordinate)
      (((sample_tendsto hz).comp (index_inj a).nat_tendsto_atTop).mono_left hU)
  refine ⟨⟨φ, φ, hzφ, rfl⟩, ?_⟩
  change (1/2 : ℝ) < (φ (F hz A)).re
  have hh : (3/5 : ℝ) ≤ (φ (F hz A)).re := by
    apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hφ (F hz A)))
    refine Eventually.of_forall fun n => ?_
    have hl := series_lower hz (show index a n ∈ A from ⟨n, rfl⟩) (sample hz (index a n)).property
    rw [sample_Q hz (index a n)] at hl
    exact hl
  linarith

private theorem fiberOpen_disjoint {z : ℂ} (hz : ‖z‖ = 1) (a b : ℕ → Bool) (hab : a ≠ b) :
    Disjoint (fiberOpen hz (Abranch a)) (fiberOpen hz (Abranch b)) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨v, φ, hφ, rfl⟩ ha hb
  change (1/2 : ℝ) < (φ (F hz (Abranch a))).re at ha
  change (1/2 : ℝ) < (φ (F hz (Abranch b))).re at hb
  have he := congrArg (fun f => (φ f).re) (F_add hz (Abranch a) (Abranch b))
  simp only [map_add, add_re, F_finite hz (branches_finite hab) φ hφ, add_zero] at he
  linarith [F_upper hz (Abranch a ∪ Abranch b) φ]

private theorem nonseparable_fiber (z : ℂ) (hz : ‖z‖ = 1) :
    ¬ TopologicalSpace.SeparableSpace (fiber z) := by
  classical
  intro h
  let := h
  have hopen (a : ℕ → Bool) : IsOpen (fiberOpen hz (Abranch a)) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      ((continuous_apply (F hz (Abranch a))).comp continuous_subtype_val))
  have hcount := Pairwise.countable_of_isOpen_disjoint
    (fiberOpen_disjoint hz) hopen (fiberOpen_nonempty hz)
  have : Countable (ℕ → Bool) := hcount
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  have he : f n n = !(f n n) := congrFun hn n
  cases hval : f n n <;> simp [hval] at he

end

end OMA.S_mo_417952

theorem OMA.solution : type_of% @OMA.S_mo_417952.main :=
  OMA.S_mo_417952.nonseparable_fiber
