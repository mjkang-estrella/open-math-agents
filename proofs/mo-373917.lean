import OMAStatements.S_mo_373917

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace OMA.S_mo_373917

private noncomputable def testTime : ℝ≥0 := 1 / 256

private lemma coe_testTime : (testTime : ℝ) = 1 / 256 := by
  norm_num [testTime]

private lemma gaussian_small_interval :
    (gaussianReal 0 testTime).real (Ioc (-(1 / 128 : ℝ)) 0) ≤ 1 / 8 := by
  let A := Ioc (-(1 / 128 : ℝ)) 0
  have ht : testTime ≠ 0 := by norm_num [testTime]
  have hs : (1 / 16 : ℝ) ≤ Real.sqrt (2 * Real.pi * (testTime : ℝ)) := by
    rw [coe_testTime, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hpdf (x : ℝ) : gaussianPDFReal 0 testTime x ≤ 16 := by
    unfold gaussianPDFReal
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * (testTime : ℝ)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)
      _ ≤ 16 := by
        rw [mul_one, inv_le_comm₀ (by linarith : 0 < Real.sqrt (2 * Real.pi * (testTime : ℝ)))
          (by norm_num : (0 : ℝ) < 16)]
        simpa using hs
  have hA : volume A ≠ ∞ := by simp [A, Real.volume_Ioc]
  have hG :
      (gaussianReal 0 testTime).real A = ∫ x in A, gaussianPDFReal 0 testTime x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ ht, ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [hG]
  calc
    _ ≤ ∫ _ in A, (16 : ℝ) ∂volume :=
      setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const hA) measurableSet_Ioc (fun x _ ↦ hpdf x)
    _ = 1 / 8 := by
      norm_num [A, setIntegral_const, measureReal_def, Real.volume_Ioc, smul_eq_mul]

private lemma gaussian_half_line :
    (gaussianReal 0 testTime).real (Ioi (-(1 / 128 : ℝ))) ≤ 5 / 8 := by
  let G := gaussianReal 0 testTime
  have hlaw : HasLaw (fun x : ℝ ↦ -x) G G := by
    exact ⟨(measurable_neg).aemeasurable, by simpa [G] using
      (gaussianReal_map_neg (μ := (0 : ℝ)) (v := testTime))⟩
  have hsym : G.real (Iio 0) = G.real (Ioi 0) := by
    change G.real {x | x < 0} = G.real {x | 0 < x}
    simpa only [neg_pos] using hlaw.measureReal_eq (p := fun x ↦ 0 < x) measurableSet_Ioi
  have hpos : G.real (Ioi 0) ≤ 1 / 2 := by
    have hmono : G.real (Iio 0) ≤ G.real (Ioi 0)ᶜ :=
      measureReal_mono (fun x hx h'x ↦ by
        change x < (0 : ℝ) at hx
        change 0 < x at h'x
        exact (not_lt_of_ge hx.le) h'x)
    have hcompl : G.real (Ioi 0) + G.real (Ioi 0)ᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := G) (s := Ioi 0) measurableSet_Ioi
    linarith
  have hsplit : Ioi (-(1 / 128 : ℝ)) = Ioc (-(1 / 128 : ℝ)) 0 ∪ Ioi 0 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 0 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  change G.real _ ≤ _
  rw [hsplit]
  have hI : G.real (Ioc (-(1 / 128 : ℝ)) 0) ≤ 1 / 8 := gaussian_small_interval
  linarith [measureReal_union_le (μ := G) (Ioc (-(1 / 128 : ℝ)) 0) (Ioi 0)]

private lemma gaussian_chernoff {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 testTime).real (Ici (-(1 / 128) - (1 / 2) * Real.log s)) ≤
      Real.exp (1 / 16) * s ^ 2 := by
  let a : ℝ := -(1 / 128) - (1 / 2) * Real.log s
  have H := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 testTime) (X := id) a
    (by norm_num : (0 : ℝ) ≤ 4) (integrable_exp_mul_gaussianReal 4)
  change (gaussianReal 0 testTime).real (Ici a) ≤ _ at H
  rw [mgf_id_gaussianReal] at H
  change (gaussianReal 0 testTime).real (Ici a) ≤ _
  convert H using 1
  rw [← Real.exp_add]
  have h : -4 * a + (0 * 4 + (testTime : ℝ) * 4 ^ 2 / 2) =
      1 / 16 + (Real.log s + Real.log s) := by rw [coe_testTime]; dsimp [a]; ring
  rw [h, Real.exp_add, Real.exp_add, Real.exp_log hs, pow_two]

private lemma hitTime_le_of_hit {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (h : Y t ω ≤ 0) : hitTime Y ω ≤ (t : ℝ≥0∞) :=
  sInf_le ⟨t, rfl, h⟩

private theorem finite_extinction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W Y : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (hEq : StoppedEquation P W Y) : extinctionTime P Y ≤ (testTime : ℝ≥0∞) := by
  by_contra! hactive
  let A (t : ℝ≥0) := {ω | (t : ℝ≥0∞) < hitTime Y ω}
  obtain ⟨hpos,heq⟩ := hEq testTime hactive
  let s := P.real (A testTime)
  have hs : 0 < s := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hsle : s ≤ 1 := measureReal_le_one
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval testTime
  have htail : ∀ᵐ ω ∂P, ω ∈ A testTime →
      -(1 / 128) - (1 / 2) * Real.log s < W testTime ω := by
    filter_upwards [heq] with ω hω hmem
    have hp : 0 < Y testTime ω := by
      by_contra! hn
      exact (not_lt_of_ge (hitTime_le_of_hit hn)) hmem
    rw [max_eq_right (by linarith : 0 ≤ Y testTime ω + 1),
      min_eq_left (by linarith : 1 ≤ Y testTime ω + 1), coe_testTime] at hω
    change Y testTime ω = _ + _ + W testTime ω + (1 / 2 : ℝ) * 1 * Real.log s at hω
    linarith
  have hlower : s ≤ Real.exp (1 / 16) * s ^ 2 := by
    calc
      s ≤ P.real {ω | -(1 / 128) - (1 / 2) * Real.log s ≤ W testTime ω} := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono_ae (htail.mono (fun _ h hmem ↦ (h hmem).le))
      _ = (gaussianReal 0 testTime).real (Ici (-(1 / 128) - (1 / 2) * Real.log s)) :=
        hlaw.measureReal_eq measurableSet_Ici
      _ ≤ _ := gaussian_chernoff hs
  have hupper : s ≤ 5 / 8 := by
    have hlog := Real.log_nonpos hs.le hsle
    calc
      s ≤ P.real {ω | -(1 / 128) < W testTime ω} := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono_ae (htail.mono (fun ω h hmem ↦ by
          change -(1 / 128 : ℝ) < W testTime ω
          linarith [h hmem]))
      _ = (gaussianReal 0 testTime).real (Ioi (-(1 / 128))) :=
        hlaw.measureReal_eq measurableSet_Ioi
      _ ≤ _ := gaussian_half_line
  have hproduct : s ≤ s * (Real.exp (1 / 16) * s) := by
    calc
      s ≤ Real.exp (1 / 16) * s ^ 2 := hlower
      _ = s * (Real.exp (1 / 16) * s) := by ring
  have h := (le_mul_iff_one_le_right hs).mp hproduct
  have h' : Real.exp (-(1 / 16 : ℝ)) ≤ s := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    simpa only [mul_comm] using h
  linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]

private noncomputable def clip {Ω : Type*} (d : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ := fun t ω => if t < d then Y t ω else 0

private theorem inf_clip (d : ℝ≥0) (A B : ℝ≥0 → Prop)
    (h : ∀ t < d, B t ↔ A t) (hB : B d) :
    sInf {u : ℝ≥0∞ | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧ B t} =
      min (sInf {u : ℝ≥0∞ | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧ A t}) (d : ℝ≥0∞) := by
  let U : Set ℝ≥0∞ := {u | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧ A t}
  let V : Set ℝ≥0∞ := {u | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧ B t}
  have hV : sInf V ≤ (d : ℝ≥0∞) := sInf_le ⟨d,rfl,hB⟩
  change sInf V = min (sInf U) (d : ℝ≥0∞)
  apply le_antisymm
  · apply le_min _ hV
    apply le_sInf
    rintro _ ⟨t,rfl,ht⟩
    by_cases hl : t < d
    · exact sInf_le ⟨t,rfl,(h t hl).mpr ht⟩
    · exact hV.trans (ENNReal.coe_le_coe.mpr (le_of_not_gt hl))
  · apply le_sInf
    rintro _ ⟨t,rfl,ht⟩
    by_cases hl : t < d
    · exact (min_le_left _ _).trans (sInf_le ⟨t,rfl,(h t hl).mp ht⟩)
    · exact (min_le_right _ _).trans (ENNReal.coe_le_coe.mpr (le_of_not_gt hl))

private theorem hitTime_clip {Ω : Type*} (d : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    hitTime (clip d Y) ω = min (hitTime Y ω) (d : ℝ≥0∞) := by
  apply inf_clip
  · intro t ht
    simp [clip,ht]
  · simp [clip]

private theorem extinctionTime_clip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) :
    extinctionTime P (clip d Y) = min (extinctionTime P Y) (d : ℝ≥0∞) := by
  apply inf_clip
  · intro t ht
    have he : ∀ ω, (fun r => clip d Y r ω) '' Iic t = (fun r => Y r ω) '' Iic t := by
      intro ω
      apply Set.image_congr
      intro r hr
      simp [clip,lt_of_le_of_lt hr ht]
    simp only [he]
  · have he : {ω | sInf ((fun r => clip d Y r ω) '' Iic d) ≤ 0} = (univ : Set Ω) := by
      apply Set.eq_univ_of_forall
      intro ω
      let S := (fun r => clip d Y r ω) '' Iic d
      change sInf S ≤ 0
      by_cases hb : BddBelow S
      · exact csInf_le hb ⟨d, mem_Iic.mpr le_rfl, by simp [clip]⟩
      · rw [Real.sInf_of_not_bddBelow hb]
    rw [he,measure_univ]

private theorem clipped_solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W Y : ℝ≥0 → Ω → ℝ) (hEq : StoppedEquation P W Y)
    (d : ℝ≥0) : StoppedEquation P W (clip d Y) := by
  intro t ht
  rw [extinctionTime_clip] at ht
  obtain ⟨htY,htd⟩ := lt_min_iff.mp ht
  have hEvent : {ω | (t : ℝ≥0∞) < hitTime (clip d Y) ω} =
      {ω | (t : ℝ≥0∞) < hitTime Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq,hitTime_clip,lt_min_iff,htd,and_true]
  have hv : clip d Y t = Y t := by
    funext ω
    exact if_pos (ENNReal.coe_lt_coe.mp htd)
  rw [hEvent,hv]
  exact hEq t htY

end OMA.S_mo_373917

open OMA.S_mo_373917

theorem OMA.solution : type_of% @OMA.S_mo_373917.main := by
  intro Ω m P hP W Y hW hHit hEq
  have h := finite_extinction P W Y hW hEq
  let Z := clip testTime Y
  have hm : Measurable (hitTime Z) := by
    have he : hitTime Z = fun ω => min (hitTime Y ω) (testTime : ℝ≥0∞) :=
      funext (hitTime_clip testTime Y)
    rw [he]
    exact hHit.min measurable_const
  have hE : extinctionTime P Z = extinctionTime P Y := by
    change extinctionTime P (clip testTime Y) = _
    rw [extinctionTime_clip,min_eq_left h]
  refine ⟨h,Z,hm,clipped_solution P W Y hEq testTime,hE,?_,?_,?_⟩
  · intro t ht
    funext ω
    exact if_pos (ENNReal.coe_lt_coe.mp (ht.trans_le h))
  · have he : {ω | hitTime Z ω = ⊤} = (∅ : Set Ω) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hw
      have ht : hitTime Z ω ≤ (testTime : ℝ≥0∞) :=
        (hitTime_clip _ _ _).le.trans (min_le_right _ _)
      exact (not_le_of_gt ENNReal.coe_lt_top) ((show hitTime Z ω = ⊤ from hw) ▸ ht)
    rw [he,measure_empty]
  · have he : {ω | ∀ t : ℝ≥0, 0 < Z t ω} = (∅ : Set Ω) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hw
      have hv := hw testTime
      simp [Z,clip] at hv
    rw [he,measure_empty]
