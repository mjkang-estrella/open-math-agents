import OMAStatements.S_mo_227710

namespace OrbitPartition

open Set Filter MeasureTheory
open scoped symmDiff ENNReal

private abbrev G := Finset ℕ

private theorem finite_code {X I : Type} [MeasurableSpace X] [Encodable I]
    (R : I → Set X) (hm : ∀ i, MeasurableSet (R i))
    (hf : ∀ x, {i | x ∈ R i}.Finite) :
    ∃ P : X → ℕ, Measurable P ∧
      ∀ x y, P x = P y ↔ ∀ i, x ∈ R i ↔ y ∈ R i := by
  classical
  let P (x : X) := Encodable.encode (hf x).toFinset
  have criterion (x y : X) : P x = P y ↔ ∀ i, x ∈ R i ↔ y ∈ R i := by
    change Encodable.encode _ = Encodable.encode _ ↔ _
    rw [Encodable.encode_injective.eq_iff, Finset.ext_iff]
    simp
  refine ⟨P, measurable_to_countable (fun y => ?_), criterion⟩
  have heq : P ⁻¹' {P y} = ⋂ i, {x | x ∈ R i ↔ y ∈ R i} := by
    ext x
    simpa using criterion x y
  rw [heq]
  exact MeasurableSet.iInter fun i => (hm i).iff (MeasurableSet.const _)

private theorem null_minima {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : G → X → X)
    (mul : ∀ g h x, T (g ∆ h) x = T g (T h x))
    (mp : ∀ g, MeasurePreserving (T g) μ μ)
    (free : ∀ᵐ x ∂μ, Function.Injective (fun g => T g x))
    (f : X → ℝ) (hf : MeasurableEmbedding f) :
    μ {x | ∀ g, f x ≤ f (T g x)} = 0 := by
  let B : Set X := {x | ∀ g, f x ≤ f (T g x)}
  have bm : MeasurableSet B := by
    change MeasurableSet {x | ∀ g, f x ≤ f (T g x)}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun g => measurableSet_le hf.measurable (hf.measurable.comp (mp g).measurable)
  change μ B = 0
  by_contra hB
  have disj : Pairwise (fun g h : G => AEDisjoint μ (T g ⁻¹' B) (T h ⁻¹' B)) := by
    intro g h hne
    change μ ((T g ⁻¹' B) ∩ (T h ⁻¹' B)) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [free] with x hx
    intro ⟨hg, hh⟩
    apply hne
    apply hx
    apply hf.injective
    have h₁ := hg (h ∆ g)
    have h₂ := hh (g ∆ h)
    rw [← mul, symmDiff_symmDiff_cancel_right] at h₁ h₂
    exact le_antisymm h₁ h₂
  have eqm := measure_iUnion₀ disj (fun g => ((mp g).measurable bm).nullMeasurableSet)
  simp_rw [fun g => (mp g).measure_preimage bm.nullMeasurableSet] at eqm
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hB] at eqm
  exact (measure_ne_top μ _) eqm

private theorem construct {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X)
    (ident : ∀ x, T ∅ x = x) (mul : ∀ g h x, T (g ∆ h) x = T g (T h x))
    (mp : ∀ g, MeasurePreserving (T g) μ μ)
    (free : ∀ᵐ x ∂μ, Function.Injective (fun g => T g x)) :
    ∃ P : X → ℕ, Measurable P ∧ ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
      S.InjOn (fun x g => P (T g x)) := by
  classical
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real X
  obtain ⟨A, hA, sep⟩ := exists_seq_separating X MeasurableSet.univ (univ : Set X)
  let B : Set X := {x | ∀ g, f x ≤ f (T g x)}
  have bm : MeasurableSet B := by
    change MeasurableSet {x | ∀ g, f x ≤ f (T g x)}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun g => measurableSet_le hf.measurable (hf.measurable.comp (mp g).measurable)
  have bz : μ B = 0 := null_minima μ T mul mp free f hf
  let S := (⋃ g, T g ⁻¹' B)ᶜ
  have sm : MeasurableSet S := (MeasurableSet.iUnion fun g => (mp g).measurable bm).compl
  have sz : μ Sᶜ = 0 := by
    simp only [S, compl_compl, measure_iUnion_null_iff]
    exact fun g => ((mp g).measure_preimage bm.nullMeasurableSet).trans bz
  let mark (n : ℕ) : Set X := ⋂ g : G, {x | g ⊆ Finset.range n → f x ≤ f (T g x)}
  have mm n : MeasurableSet (mark n) := MeasurableSet.iInter fun g =>
    (MeasurableSet.const _).imp (measurableSet_le hf.measurable (hf.measurable.comp (mp g).measurable))
  let R (i : ℕ × G) : Set X :=
    {x | x ∉ B ∧ i.2 ⊆ Finset.range i.1 ∧ x ∈ mark i.1 ∧ T i.2 x ∈ A i.1}
  have rm i : MeasurableSet (R i) := bm.compl.inter ((MeasurableSet.const _).inter
    ((mm i.1).inter ((mp i.2).measurable (hA i.1))))
  have rf (x : X) : {i | x ∈ R i}.Finite := by
    by_cases hx : x ∈ B
    · suffices {i | x ∈ R i} = ∅ by rw [this]; exact finite_empty
      ext i
      simp [R, hx]
    change ¬ ∀ g, f x ≤ f (T g x) at hx
    push Not at hx
    obtain ⟨g,hg⟩ := hx
    obtain ⟨k,hk⟩ := g.exists_nat_subset_range
    apply ((Finset.range k).product (Finset.range k).powerset).finite_toSet.subset
    rintro ⟨n,j⟩ hi
    obtain ⟨_,hj,hm,_⟩ := hi
    have hnk : n < k := by
      by_contra! h
      exact (not_le.mpr hg) ((mem_iInter.mp hm g) (hk.trans (Finset.range_mono h)))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hnk,
      Finset.mem_powerset.mpr (hj.trans (Finset.range_mono hnk.le))⟩
  obtain ⟨P, hp, criterion⟩ := finite_code R rm rf
  refine ⟨P, hp, S, sm, sz, ?_⟩
  have transfer (x y : X) (hx : x ∈ S)
      (he : (fun g => P (T g x)) = fun g => P (T g y)) (n : ℕ) (ha : x ∈ A n) : y ∈ A n := by
    obtain ⟨g, hg, hgmin⟩ := (Finset.range n).powerset.exists_min_image (fun g => f (T g x))
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hg' := Finset.mem_powerset.mp hg
    have invol (z : X) : T g (T g z) = z := by simpa [← mul, symmDiff_self] using ident z
    have hm : T g x ∈ mark n := by
      apply mem_iInter.mpr
      intro h hh
      rw [← mul]
      exact hgmin _ (Finset.mem_powerset.mpr (symmDiff_le_sup.trans (sup_le hh hg')))
    have hB : T g x ∉ B := fun hb => hx (mem_iUnion.mpr ⟨g, hb⟩)
    have hr : T g x ∈ R (n,g) := ⟨hB, hg', hm, (invol x).symm ▸ ha⟩
    have hr' := ((criterion _ _).mp (congrFun he g) (n,g)).mp hr
    simpa only [invol] using hr'.2.2.2
  intro x hx y hy he
  exact sep x (mem_univ x) y (mem_univ y) fun n =>
    ⟨transfer x y hx he n, transfer y x hy he.symm n⟩

end OrbitPartition

open OrbitPartition in
theorem OMA.solution : type_of% @OMA.S_mo_227710.main := by
  intro X _ _ μ _ T ident mul mp free _
  exact construct μ T ident mul mp free
