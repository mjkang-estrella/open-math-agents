import OMAStatements.S_mo_503598

namespace CavalieriPlane
open OMA.S_mo_503598 Set MeasureTheory
open scoped ENNReal

private def rel : Setoid interval where
  r x y := ∃ q : ℚ, (x:ℝ) = (y:ℝ)+q
  iseqv := ⟨fun x => ⟨0,by simp⟩,by
    rintro x y ⟨q,hq⟩; exact ⟨-q,by push_cast; linarith⟩,by
    rintro x y z ⟨q,hq⟩ ⟨r,hr⟩; exact ⟨r+q,by push_cast; linarith⟩⟩

private noncomputable def rep (c : Quotient rel) : ℝ := c.out.val
private def V : Set ℝ := range rep
private lemma V_sub : V ⊆ interval := by rintro _ ⟨c,rfl⟩; exact c.out.property
private lemma V_unique {a b : ℝ} (ha : a ∈ V) (hb : b ∈ V) {q : ℚ} (h : a=b+q) : a=b := by
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hb
  have he : Quotient.mk rel c.out = Quotient.mk rel d.out := Quotient.sound ⟨q,h⟩
  simp only [Quotient.out_eq] at he
  exact congrArg rep he
private lemma V_cover {x : ℝ} (hx : x ∈ interval) : ∃ q : ℚ, x-q ∈ V := by
  let z : interval := ⟨x,hx⟩
  let c := Quotient.mk rel z
  have hr : rel.r z c.out := Quotient.exact (Quotient.out_eq c).symm
  obtain ⟨q,hq⟩ := hr
  refine ⟨q,c,?_⟩
  change (c.out:ℝ) = x-q
  change x = (c.out:ℝ)+q at hq
  linarith

private def H : Set ℝ := Ico 0 (1/2)
private def J : Set ℝ := Ico (1/2) 1
private def box := V ×ˢ H
private lemma intervals : H ⊆ interval ∧ J ⊆ interval ∧ Disjoint H J := by
  refine ⟨fun x hx => ⟨hx.1,lt_trans hx.2 (by norm_num)⟩,
    fun x hx => ⟨le_trans (by norm_num) hx.1,hx.2⟩,Set.disjoint_left.mpr ?_⟩
  intro x h j; exact not_lt_of_ge j.1 h.2

private lemma translates_disjoint {q r : ℚ} (h : q ≠ r) :
    Disjoint (translate q box) (translate r box) := by
  apply Set.disjoint_left.mpr
  rintro ⟨x,y⟩ hq hr
  have he := V_unique hq.1 hr.1 (q := r-q) (by push_cast; ring)
  exact h (by exact_mod_cast (show (q:ℝ)=(r:ℝ) by linarith))

private lemma cover : interval ×ˢ H ⊆ ⋃ q : ℚ, translate q box := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨q,hq⟩ := V_cover hx
  exact mem_iUnion.mpr ⟨q,hq,hy⟩

private lemma borel_rect (a b c d : ℝ) : @MeasurableSet _ (borel (ℝ × ℝ)) (Ico a b ×ˢ Ico c d) := by
  rw [← BorelSpace.measurable_eq]
  exact measurableSet_Ico.prod measurableSet_Ico

private lemma rectangle {n : MeasurableSpace (ℝ × ℝ)} {ν : @Measure _ n}
    (hn : planeExtension n ν) (a b c d : ℝ) :
    ν (Ico a b ×ˢ Ico c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [hn.2 _ (borel_rect ..),areaMeasure,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]

private lemma line_borel (a b : ℝ) : @MeasurableSet _ (borel ℝ) (Ico a b) := measurableSet_Ico

private lemma line_length {m : MeasurableSpace ℝ} {μ : @Measure _ m}
    (hm : lineExtension m μ) (a b : ℝ) : μ (Ico a b) = ENNReal.ofReal (b-a) := by
  rw [hm.2 _ (line_borel a b),lengthMeasure,Real.volume_Ico]

private lemma mass_contra {n : MeasurableSpace (ℝ × ℝ)} {ν : @Measure _ n}
    (hn : planeExtension n ν) (hb : @MeasurableSet _ n box)
    (ht : ∀ r : ℝ, @MeasurableSet _ n (translate r box) ∧ ν (translate r box) = ν box) : False := by
  have hsmall := rectangle hn 0 1 0 (1/2)
  have hbig := rectangle hn 0 2 0 (1/2)
  letI : MeasurableSpace (ℝ × ℝ) := n
  let seq (i : ℕ) : ℚ := 1/((i:ℚ)+1)
  have hs_inj : Function.Injective seq := by
    intro i j h; suffices (i:ℚ)=(j:ℚ) by exact_mod_cast this
    dsimp [seq] at h
    simpa only [one_div,inv_inj,add_left_inj] using h
  have hle : (⋃ i : ℕ, translate (seq i) box) ⊆ Ico 0 2 ×ˢ H := by
    rintro ⟨x,y⟩ h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨hv,hy⟩ := hi
    have hx := V_sub hv
    have hs : 0 ≤ (seq i : ℝ) ∧ (seq i : ℝ) ≤ 1 := by
      dsimp [seq]; push_cast; constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,hy⟩
  have zero : ν box = 0 := by
    by_contra h
    have he := measure_mono (μ := ν) hle
    rw [measure_iUnion (fun i j hij => translates_disjoint (hs_inj.ne hij)) (fun i => (ht _).1)] at he
    simp_rw [(ht _).2] at he
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at he
    change ∞ ≤ ν (Ico 0 2 ×ˢ Ico 0 (1/2)) at he
    rw [hbig] at he
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).not_ge he
  have hall : ν (⋃ q : ℚ, translate q box) = 0 :=
    measure_iUnion_null fun q => (ht q).2.trans zero
  have he := measure_mono_null cover hall
  change ν (Ico 0 1 ×ˢ Ico 0 (1/2)) = 0 at he
  rw [hsmall] at he
  norm_num at he

end CavalieriPlane

open OMA.S_mo_503598 CavalieriPlane Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503598.main) := by
  rintro ⟨m,n,μ,ν,hm,hn,ht,hc⟩
  let E := interval ×ˢ H
  let Y := box ∪ ((interval \ V) ×ˢ J)
  have he : @MeasurableSet _ n E := hn.1 _ (borel_rect 0 1 0 (1/2))
  have hsub : Y ⊆ interval ×ˢ interval := by
    rintro ⟨x,y⟩ (h|h)
    · exact ⟨V_sub h.1,intervals.1 h.2⟩
    · exact ⟨h.1.1,intervals.2.1 h.2⟩
  have hswap : μ H = μ J := by
    rw [H,J,line_length hm,line_length hm]
    norm_num
  have hH : @MeasurableSet _ m H := hm.1 _ (line_borel _ _)
  have hJ : @MeasurableSet _ m J := hm.1 _ (line_borel _ _)
  have hy : @MeasurableSet _ n Y := (hc E Y (Set.prod_mono Subset.rfl intervals.1) hsub he (by
    intro x
    by_cases hv : x ∈ V
    · have hi := V_sub hv
      simpa [sectionAt,E,Y,box,hv,hi,Set.ext_iff] using (show @MeasurableSet _ m H ∧ @MeasurableSet _ m H ∧ μ H=μ H from ⟨hH,hH,rfl⟩)
    by_cases hi : x ∈ interval
    · simpa [sectionAt,E,Y,box,hv,hi,Set.ext_iff] using (show @MeasurableSet _ m H ∧ @MeasurableSet _ m J ∧ μ H=μ J from ⟨hH,hJ,hswap⟩)
    · simp [sectionAt,E,Y,box,hv,hi])).1
  have eqbox : box = Y ∩ E := by
    ext ⟨x,y⟩
    constructor
    · intro h; exact ⟨Or.inl h,V_sub h.1,h.2⟩
    · rintro ⟨h|h,h'⟩
      · exact h
      · exact (Set.disjoint_left.mp intervals.2.2 h'.2 h.2).elim
  have hb : @MeasurableSet _ n box := eqbox ▸ hy.inter he
  exact mass_contra hn hb (fun r => ht r box hb)
