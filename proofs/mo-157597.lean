import OMAStatements.S_mo_157597

namespace OMA.S_mo_157597

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

private def diamond (L : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 2 * L ∧ |x.2| ≤ 4 * x.1 / L ∧ |x.2| ≤ 4 * (2 * L - x.1) / L}

private def cube (d : ℕ) : Set (Fin d → ℝ) :=
  univ.pi fun _ ↦ Icc (-1) 1

private def outer (L : ℝ) : Set (ℝ × ℝ) := Icc 0 (2 * L) ×ˢ Icc (-4) 4

private def innerBox (L r : ℝ) : Set (ℝ × ℝ) :=
  Icc (L * r / 2) (L * r) ×ˢ Icc (-(2 * r)) (2 * r)

private theorem diamond_closed (L : ℝ) : IsClosed (diamond L) :=
  (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_const).inter <|
      (isClosed_le (f := fun x : ℝ × ℝ ↦ |x.2|) (g := fun x ↦ 4 * x.1 / L)
        (by fun_prop) (by fun_prop)).inter
      (isClosed_le (f := fun x : ℝ × ℝ ↦ |x.2|) (g := fun x ↦ 4 * (2 * L - x.1) / L)
        (by fun_prop) (by fun_prop))

private theorem diamond_subset_outer {L : ℝ} (hL : 0 < L) :
    diamond L ⊆ outer L := by
  intro x hx
  obtain ⟨hx₀, hx₂, ha, hb⟩ := hx
  have habs : |x.2| ≤ 4 := by
    by_cases h : x.1 ≤ L
    · have h' : 4 * x.1 / L ≤ 4 := (div_le_iff₀ hL).mpr (by linarith)
      exact ha.trans h'
    · have h' : 4 * (2 * L - x.1) / L ≤ 4 := (div_le_iff₀ hL).mpr (by linarith)
      exact hb.trans h'
  exact ⟨⟨hx₀, hx₂⟩, abs_le.mp habs⟩

private theorem diamond_convex (L : ℝ) : Convex ℝ (diamond L) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₂, hxa, hxb⟩ := hx
  obtain ⟨hy₀, hy₂, hya, hyb⟩ := hy
  change 0 ≤ a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 ≤ 2 * L ∧
    |a * x.2 + b * y.2| ≤ 4 * (a * x.1 + b * y.1) / L ∧
    |a * x.2 + b * y.2| ≤ 4 * (2 * L - (a * x.1 + b * y.1)) / L
  have habs : |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x.2) (b * y.2)
  have hill : a * (2 * L - x.1) + b * (2 * L - y.1) =
      2 * L - (a * x.1 + b * y.1) := by
    linear_combination (2 * L) * hab
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀), ?_, ?_, ?_⟩
  · calc
      _ ≤ a * (2 * L) + b * (2 * L) :=
        add_le_add (mul_le_mul_of_nonneg_left hx₂ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  · refine habs.trans ((add_le_add (mul_le_mul_of_nonneg_left hxa ha)
      (mul_le_mul_of_nonneg_left hya hb)).trans_eq ?_)
    ring
  · refine habs.trans ((add_le_add (mul_le_mul_of_nonneg_left hxb ha)
      (mul_le_mul_of_nonneg_left hyb hb)).trans_eq ?_)
    rw [← hill]
    ring

private theorem inner_subset_diamond {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hr₁ : r ≤ 1) :
    innerBox L r ⊆ diamond L := by
  rintro x ⟨⟨hx₀, hx₁⟩, hz⟩
  have hLr : L * r ≤ L := mul_le_of_le_one_right hL.le hr₁
  have hz' : |x.2| ≤ 2 * r := abs_le.mpr hz
  refine ⟨(by nlinarith [mul_nonneg hL.le hr.le]), by linarith, ?_, ?_⟩
  · refine hz'.trans ((le_div_iff₀ hL).mpr ?_)
    nlinarith
  · refine hz'.trans ((le_div_iff₀ hL).mpr ?_)
    nlinarith

private theorem cube_compact (d : ℕ) : IsCompact (cube d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem cube_convex (d : ℕ) : Convex ℝ (cube d) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

private theorem box_area (d : ℕ) (a b c e : ℝ) :
    (volume : Measure (Ambient d)) ((Icc a b ×ˢ Icc c e) ×ˢ cube d) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (e - c) * volume (cube d) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]

private theorem box_upper (d : ℕ) (L : ℝ) (hL : 0 < L) :
    (volume : Measure (Ambient d)) (outer L ×ˢ cube d) =
      ENNReal.ofReal (16 * L) * volume (cube d) := by
  rw [outer, box_area, sub_zero, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L)]
  congr 1
  ring

private theorem box_lower (d : ℕ) (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    (volume : Measure (Ambient d)) (innerBox L r ×ˢ cube d) =
      ENNReal.ofReal (2 * L * r ^ 2) * volume (cube d) := by
  rw [innerBox, box_area, ← ENNReal.ofReal_mul (by nlinarith [mul_nonneg hL.le hr.le])]
  ring_nf

private theorem cube_volume (d : ℕ) : volume (cube d) = (ENNReal.ofReal 2) ^ d := by
  rw [cube, volume_pi_pi]
  simp [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num]

private theorem has_inball_and_symmetry (d : ℕ) (L : ℝ) (hL : 2 ≤ L) :
    ∃ c : Ambient d, {x | euclideanSq (x - c) ≤ 1} ⊆ diamond L ×ˢ cube d ∧
      ∀ x ∈ diamond L ×ˢ cube d, (2 : ℝ) • c - x ∈ diamond L ×ˢ cube d := by
  have hL₀ : 0 < L := by linarith
  refine ⟨((L, 0), 0), ?_, ?_⟩
  · intro x hx
    change (x.1.1 - L) ^ 2 + (x.1.2 - 0) ^ 2 +
      (∑ i : Fin d, (x.2 i - 0) ^ 2) ≤ 1 at hx
    simp only [sub_zero] at hx
    have hs : 0 ≤ ∑ i : Fin d, x.2 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h₁ : |x.1.1 - L| ≤ 1 := by
      apply abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1.2] : (x.1.1 - L) ^ 2 ≤ 1 ^ 2)
      norm_num
    have h₂ : |x.1.2| ≤ 1 := by
      apply abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x.1.1 - L)] : x.1.2 ^ 2 ≤ 1 ^ 2)
      norm_num
    obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
    refine ⟨⟨by linarith, by linarith, ?_, ?_⟩, ?_⟩
    · exact h₂.trans ((le_div_iff₀ hL₀).mpr (by linarith))
    · exact h₂.trans ((le_div_iff₀ hL₀).mpr (by linarith))
    · intro i _
      have hi : x.2 i ^ 2 ≤ ∑ j : Fin d, x.2 j ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ x.2 j ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact abs_le.mp (abs_le_of_sq_le_sq (by
        nlinarith [sq_nonneg (x.1.1 - L), sq_nonneg x.1.2] : x.2 i ^ 2 ≤ 1 ^ 2) (by norm_num))
  · rintro x ⟨⟨hx₀, hx₁, hza, hzb⟩, hrest⟩
    refine ⟨?_, ?_⟩
    · change 0 ≤ 2 * L - x.1.1 ∧ 2 * L - x.1.1 ≤ 2 * L ∧
        |2 * 0 - x.1.2| ≤ 4 * (2 * L - x.1.1) / L ∧
        |2 * 0 - x.1.2| ≤ 4 * (2 * L - (2 * L - x.1.1)) / L
      have h : 2 * L - (2 * L - x.1.1) = x.1.1 := by ring
      simp only [mul_zero, zero_sub, abs_neg, h]
      exact ⟨sub_nonneg.mpr hx₁, sub_le_self _ hx₀, hzb, hza⟩
    · intro i hi
      have hh := hrest i hi
      change -(1 : ℝ) ≤ 2 * 0 - x.2 i ∧ 2 * 0 - x.2 i ≤ 1
      constructor <;> linarith [hh.1, hh.2]

private theorem gaussian_interval_bound (σ : ℝ≥0) (hs : 0 < σ)
    (a b : ℝ) (hab : a ≤ b) :
    gaussianReal 0 (σ ^ 2) (Icc a b) ≤ ENNReal.ofReal ((b - a) / (σ : ℝ)) := by
  have hs' : 0 < (σ : ℝ) := hs
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  have hp : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hroot : (σ : ℝ) ≤ Real.sqrt (2 * Real.pi * ((σ ^ 2 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_pow, ← Real.sqrt_sq σ.coe_nonneg]
    apply Real.sqrt_le_sqrt
    simpa using mul_le_mul_of_nonneg_right hp (sq_nonneg (σ : ℝ))
  have hpdf (x : ℝ) : gaussianPDFReal 0 (σ ^ 2) x ≤ 1 / (σ : ℝ) := by
    rw [gaussianPDFReal_def]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((σ ^ 2 : ℝ≥0) : ℝ))) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * ((σ ^ 2 : ℝ≥0) : ℝ)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        simpa only [one_div] using one_div_le_one_div_of_le hs' hroot

  rw [gaussianReal_apply 0 hv]
  calc
    _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (1 / (σ : ℝ)) :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpdf x)
    _ = ENNReal.ofReal ((b - a) / (σ : ℝ)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private theorem gaussian_tail_bound (σ : ℝ≥0) (γ : ℝ) (hs : 0 < σ) (hg : 0 < γ) :
    gaussianReal 0 (σ ^ 2) (Ioi (4 * (σ : ℝ) / γ)) ≤ ENNReal.ofReal (γ ^ 2 / 16) := by
  have hs' : 0 < (σ : ℝ) := hs
  let g := gaussianReal 0 (σ ^ 2)
  let R : ℝ := 4 * (σ : ℝ) / γ
  have hR : 0 < R := by positivity
  have cheb := meas_ge_le_variance_div_sq (μ := g) (X := id)
    (memLp_id_gaussianReal (μ := 0) (v := σ ^ 2) 2) hR
  have hmean : ∫ x, id x ∂g = 0 := integral_id_gaussianReal
  rw [hmean, show variance id g = ((σ ^ 2 : ℝ≥0) : ℝ) from variance_id_gaussianReal] at cheb
  change g (Ioi R) ≤ _
  have hmono : Ioi R ⊆ {w | R ≤ |id w - 0|} := by
    intro x hx
    change R < x at hx
    simpa [abs_of_pos (hR.trans hx)] using hx.le
  refine (measure_mono hmono).trans (cheb.trans_eq ?_)
  congr 1
  push_cast
  dsimp [R]
  field_simp
  ring

private theorem small_near_tip {d : ℕ} (σ : ℝ≥0) (γ : ℝ)
    (hs : 0 < σ) (hg : 0 < γ) (hg₁ : γ ≤ 1) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hrDef : r = (σ : ℝ) * γ / 20)
    (hR : L * r = 4 * (σ : ℝ) / γ) {y : Ambient d}
    (hy : y ∈ innerBox L r ×ˢ cube d) :
    localMass σ (diamond L ×ˢ cube d) y < ENNReal.ofReal γ := by
  let G := gaussianReal 0 (σ ^ 2)
  let A : Set (Ambient d) := (Ioi (L * r) ×ˢ univ) ×ˢ univ
  let B : Set (Ambient d) :=
    (univ ×ˢ Icc (-y.1.2 - 8 * r) (-y.1.2 + 8 * r)) ×ˢ univ
  have hsubset : {e : Ambient d | y + e ∈ diamond L ×ˢ cube d} ⊆ A ∪ B := by
    intro e he
    by_cases hx : L * r < e.1.1
    · exact Or.inl ⟨⟨hx, mem_univ _⟩, mem_univ _⟩
    · right
      have hy₁ : y.1.1 ≤ L * r := hy.1.1.2
      have he' : |y.1.2 + e.1.2| ≤ 4 * (y.1.1 + e.1.1) / L :=
        he.1.2.2.1
      have hrad : 4 * (y.1.1 + e.1.1) / L ≤ 8 * r := by
        apply (div_le_iff₀ hL).mpr
        linarith [le_of_not_gt hx]
      obtain ⟨hl, hu⟩ := abs_le.mp (he'.trans hrad)
      exact ⟨⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, mem_univ _⟩
  have hA : noise d σ A ≤ ENNReal.ofReal (γ ^ 2 / 16) := by
    change (G.prod G).prod (Measure.pi fun _ : Fin d ↦ G) A ≤ _
    dsimp only [A]
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one, hR]
    exact gaussian_tail_bound σ γ hs hg
  have hB : noise d σ B ≤ ENNReal.ofReal (4 * γ / 5) := by
    change (G.prod G).prod (Measure.pi fun _ : Fin d ↦ G) B ≤ _
    dsimp only [B]
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    refine (gaussian_interval_bound σ hs _ _ (by linarith)).trans_eq ?_
    congr 1
    have hs' : (σ : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [hrDef]
    field_simp
    ring
  have hsum : ENNReal.ofReal (γ ^ 2 / 16) + ENNReal.ofReal (4 * γ / 5) <
      ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff hg |>.mpr
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
  exact ((measure_mono hsubset).trans ((measure_union_le A B).trans (add_le_add hA hB))).trans_lt hsum

end OMA.S_mo_157597

open OMA.S_mo_157597 MeasureTheory Set
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_157597.main := by
  intro d σ hs hs₁ γ hg hg₁
  have hs' : 0 < (σ : ℝ) := hs
  have hs₁' : (σ : ℝ) ≤ 1 := hs₁
  let L : ℝ := 80 / γ ^ 2
  let r : ℝ := (σ : ℝ) * γ / 20
  have hL : 2 ≤ L := by
    apply (le_div_iff₀ (sq_pos_of_pos hg)).mpr
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
  have hL' : 0 < L := by linarith
  have hr : 0 < r := by positivity
  have hr₁ : r ≤ 1 := by
    dsimp [r]
    nlinarith [mul_nonneg hs'.le (sub_nonneg.mpr hg₁)]
  have hR : L * r = 4 * (σ : ℝ) / γ := by
    dsimp [L, r]
    field_simp
    ring
  let K : Set (Ambient d) := diamond L ×ˢ cube d
  let S : Set (Ambient d) := innerBox L r ×ˢ cube d
  have hU : K ⊆ outer L ×ˢ cube d :=
    prod_mono (diamond_subset_outer hL') Subset.rfl
  have hS : S ⊆ K := prod_mono (inner_subset_diamond hL' hr hr₁) Subset.rfl
  have hcompact : IsCompact K := by
    refine IsCompact.of_isClosed_subset ?_ ((diamond_closed L).prod (cube_compact d).isClosed) hU
    exact (isCompact_Icc.prod isCompact_Icc).prod (cube_compact d)
  have hpos : 0 < volume K := by
    apply lt_of_lt_of_le ?_ (measure_mono hS)
    rw [show S = innerBox L r ×ˢ cube d from rfl, box_lower d L r hL' hr, cube_volume]
    positivity
  have hfail : S ⊆ {y ∈ K | localMass σ K y < ENNReal.ofReal γ} := fun y hy ↦
    ⟨hS hy, small_near_tip σ γ hs hg hg₁ hL' hr rfl hR hy⟩
  refine ⟨K, hcompact, (diamond_convex L).prod (cube_convex d),
    has_inball_and_symmetry d L hL, hpos, hcompact.measure_lt_top, ?_⟩
  let c : ℝ := (((σ : ℝ) * γ / 32) ^ 2 / 4)
  have hc : c * (16 : ℝ) ≤ 2 * r ^ 2 := by
    dsimp [c, r]
    nlinarith [sq_nonneg ((σ : ℝ) * γ)]
  have hcL : c * (16 * L) ≤ 2 * L * r ^ 2 := by
    calc
      c * (16 * L) = (c * 16) * L := by ring
      _ ≤ (2 * r ^ 2) * L := mul_le_mul_of_nonneg_right hc hL'.le
      _ = 2 * L * r ^ 2 := by ring
  calc
    _ ≤ ENNReal.ofReal c * volume (outer L ×ˢ cube d) := by
      gcongr
    _ = ENNReal.ofReal (c * (16 * L)) * volume (cube d) := by
      rw [box_upper d L hL', ← mul_assoc, ← ENNReal.ofReal_mul (by dsimp [c]; positivity)]
    _ ≤ ENNReal.ofReal (2 * L * r ^ 2) * volume (cube d) := by
      gcongr
    _ = volume S := (box_lower d L r hL' hr).symm
    _ ≤ _ := measure_mono hfail
