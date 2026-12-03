import OMAStatements.S_mo_197844

namespace OMA.X_mo_197844

open OMA.S_mo_197844 Set MeasureTheory
open scoped ENNReal

def base : Set (Horizontal 1) := Metric.ball 0 4
noncomputable def roof (x : Horizontal 1) : ℝ := 1 + ‖x‖
noncomputable def dataFn (z : Point 1) : ℝ := 10 * z.1 0 * z.2
abbrev region := subgraph base roof
def coord (t : ℝ) : Horizontal 1 := fun _ => t

theorem region_iff (t y : ℝ) : (coord t,y) ∈ region ↔
    |t| < 4 ∧ 0 ≤ y ∧ y < 1 + |t| := by
  have hn : ‖coord t‖ = |t| := (pi_norm_const (ι := Fin 1) t).trans (Real.norm_eq_abs _)
  simp [region, subgraph, base, roof, Metric.mem_ball, hn]

theorem bounded_region : Bornology.IsBounded region := by
  have hd : Bornology.IsBounded base := Metric.isBounded_ball
  apply (hd.prod (isCompact_Icc (α := ℝ) (a := 0) (b := 5)).isBounded).subset
  intro z hz
  have hx : ‖z.1‖ < 4 := by simpa [base, Metric.mem_ball] using hz.1
  exact ⟨hz.1, hz.2.1, by have h := hz.2.2; change z.2 < 1 + ‖z.1‖ at h; linarith⟩

theorem lip_roof : LipschitzOnWith 1 roof base := by
  apply LipschitzWith.lipschitzOnWith
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simpa [roof, Real.dist_eq, dist_eq_norm] using (abs_norm_sub_norm_le x z)

theorem trace_on_interval {v : Point 1 → ℝ} {y a b : ℝ} {w : ℝ → ℝ}
    (heq : Set.EqOn v dataFn region) (hw : Continuous w)
    (hline : (fun t => v (coord t,y)) =ᵐ[volume] w)
    (hab : a < b) (hinside : ∀ t ∈ Ioo a b, (coord t,y) ∈ region) :
    Set.EqOn w (fun t => 10*t*y) (Icc a b) := by
  have h : w =ᵐ[volume.restrict (Ioo a b)] fun t => 10*t*y := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hline] with t ht htmem
    rw [← ht]
    exact heq (hinside t htmem)
  have h' := Measure.eqOn_open_of_ae_eq h isOpen_Ioo hw.continuousOn
    (by fun_prop)
  rw [← closure_Ioo hab.ne]
  exact h'.closure hw (by fun_prop)

theorem norm_jump {v : Point 1 → ℝ} {G : Point 1 → Vector 1} {y : ℝ}
    (hy : y ∈ Ioo (2:ℝ) 3) (heq : Set.EqOn v dataFn region)
    (hline : OnLine (fun t => v (coord t,y)) (fun t => G (coord t,y) 0)) :
    (10 : ℝ≥0∞) ≤ ‖∫ t in Ioc (1-y) (y-1), G (coord t,y) 0‖ₑ := by
  obtain ⟨w, hw, hvw, hint⟩ := hline
  obtain ⟨hylo, hyhi⟩ := hy
  have hl := trace_on_interval (a := -4) (b := 1-y) heq hw hvw (by linarith) (by
    intro t ht
    rw [region_iff, abs_of_neg (by have := ht.2; linarith)]
    exact ⟨by have := ht.1; linarith, by linarith, by have := ht.2; linarith⟩)
  have hr := trace_on_interval (a := y-1) (b := 4) heq hw hvw (by linarith) (by
    intro t ht
    rw [region_iff, abs_of_pos (by have := ht.1; linarith)]
    exact ⟨ht.2, by linarith, by have := ht.1; linarith⟩)
  have hl' := hl (show 1-y ∈ Icc (-4) (1-y) from ⟨by linarith, le_rfl⟩)
  have hr' := hr (show y-1 ∈ Icc (y-1) 4 from ⟨le_rfl, by linarith⟩)
  rw [← intervalIntegral.integral_of_le (show 1-y ≤ y-1 by linarith), (hint _ _).2, hl', hr']
  change (10:ℝ≥0∞) ≤ ‖10*(y-1)*y - 10*(1-y)*y‖ₑ
  have hd : 10 ≤ 10*(y-1)*y - 10*(1-y)*y := by nlinarith [sq_nonneg (y-2)]
  rw [Real.enorm_eq_ofReal (by linarith)]
  exact_mod_cast ENNReal.ofReal_le_ofReal hd

noncomputable def cost (G : Point 1 → Vector 1) (y : ℝ) (x : Horizontal 1) : ℝ≥0∞ := by
  classical
  exact if (x,y) ∈ region then 0 else ENNReal.ofReal (‖G (x,y)‖ ^ (2:ℝ))

theorem slice_bound {v : Point 1 → ℝ} {G : Point 1 → Vector 1} {y : ℝ}
    (hy : y ∈ Ioo (2:ℝ) 3) (heq : Set.EqOn v dataFn region)
    (hline : OnLine (fun t => v (coord t,y)) (fun t => G (coord t,y) 0)) :
    1 ≤ ∫⁻ x, cost G y x := by
  let J := Ioc (1-y) (y-1)
  have hpt : ∀ t ∈ J, ‖G (coord t,y) 0‖ₑ ≤ 1 + cost G y (coord t) := by
    intro t ht
    have hgap : (coord t,y) ∉ region := by
      rw [region_iff]
      intro h
      have hbound : |t| ≤ y-1 := abs_le.mpr ⟨by have := ht.1; linarith, ht.2⟩
      linarith [h.2.2]
    have hnorm := PiLp.norm_apply_le (G (coord t,y)) (0 : Fin 2)
    have habs : |G (coord t,y) 0| ≤ 1 + ‖G (coord t,y)‖^2 := by
      rw [Real.norm_eq_abs] at hnorm
      nlinarith [sq_nonneg (‖G (coord t,y)‖ - 1)]
    classical
    rw [cost, if_neg hgap, Real.rpow_two, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal habs
  have hj : volume J ≤ 4 := by
    rw [Real.volume_Ioc]
    have h : y-1-(1-y) ≤ 4 := by linarith [hy.2]
    exact_mod_cast ENNReal.ofReal_le_ofReal h
  have hchange : (∫⁻ t, cost G y (coord t)) = ∫⁻ x, cost G y x := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    exact ((volume_preserving_funUnique (Fin 1) ℝ).symm e).lintegral_comp_emb
      e.symm.measurableEmbedding _
  have bound : (10:ℝ≥0∞) ≤ 4 + ∫⁻ x, cost G y x := calc
    (10:ℝ≥0∞) ≤ ‖∫ t in J, G (coord t,y) 0‖ₑ := norm_jump hy heq hline
    _ ≤ ∫⁻ t in J, ‖G (coord t,y) 0‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t in J, 1 + cost G y (coord t) :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hpt))
    _ = volume J + ∫⁻ t in J, cost G y (coord t) := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ 4 + ∫⁻ t, cost G y (coord t) :=
      add_le_add hj (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
    _ = _ := by rw [hchange]
  by_contra! h
  have h' := add_le_add (le_refl (4 : ℝ≥0∞)) h.le
  exact (by norm_num : ¬ (10:ℝ≥0∞) ≤ 4+1) (bound.trans h')

theorem lower_bound {v : Point 1 → ℝ} {G : Point 1 → Vector 1}
    (hz : ZeroTrace 2 v G) (heq : Set.EqOn v dataFn region) :
    1 ≤ exterior region 2 G := by
  have hl := hz.2.2.2.1 (0 : Fin 1)
  have hslice : ∀ᵐ y ∂volume.restrict (Ioo (2:ℝ) 3), 1 ≤ ∫⁻ x, cost G y x := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hl] with y hy hym
    obtain ⟨x, hx⟩ := hy.exists
    have hup (t : ℝ) : Function.update x 0 t = coord t := by
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp [coord]
    simp only [hup] at hx
    exact slice_bound hym heq hx
  calc
    (1:ℝ≥0∞) = ∫⁻ _ in Ioo (2:ℝ) 3, (1:ℝ≥0∞) := by
      simp [Real.volume_Ioo]
      norm_num
    _ ≤ ∫⁻ y in Ioo (2:ℝ) 3, ∫⁻ x, cost G y x := lintegral_mono_ae hslice
    _ ≤ ∫⁻ y in Ioi (0:ℝ), ∫⁻ x, cost G y x :=
      lintegral_mono_set (fun y hy => lt_trans (by norm_num : (0:ℝ)<2) hy.1)
    _ = exterior region 2 G := rfl

end OMA.X_mo_197844

open MeasureTheory Set OMA.S_mo_197844 OMA.X_mo_197844 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197844.main) := by
  intro h
  have hc : ContDiff ℝ 1 dataFn := by unfold dataFn; fun_prop
  obtain ⟨v, G, hz, heq, henergy⟩ := h 1 base roof dataFn Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (by norm_num)) (convex_ball _ _) Metric.isBounded_ball
    ⟨1, lip_roof⟩ (fun x _ => by unfold roof; positivity) bounded_region hc.contDiffOn
    (fun z _ hz => by simp [dataFn, hz]) 2 (by norm_num) 1 (by norm_num)
  have hlow := lower_bound hz heq
  rw [ENNReal.ofReal_one] at henergy
  exact (not_lt_of_ge hlow) henergy

