import OMAStatements.S_mo_104582

namespace OMA.EpigraphCodes

open Set Filter MeasureTheory Classical
open scoped Topology NNReal ENNReal
open OMA.S_mo_104582

private abbrev Bits := ℕ → Bool
private abbrev Baire := ℕ → ℕ
private abbrev Rows := ℕ → ℕ → Bool
private abbrev Interval := Set.Icc (0 : ℝ) 1

private def initial {α : Type*} (x : ℕ → α) (n : ℕ) : List α :=
  List.ofFn (fun i : Fin n ↦ x i)

private lemma prefix_eq_at {α : Type*} {x y : ℕ → α} {n i : ℕ} (hi : i < n)
    (h : initial x n = initial y n) : x i = y i :=
  congrFun (List.ofFn_injective h) (⟨i, hi⟩ : Fin n)

private def permitted (p x : Bits) (s : List ℕ) : Prop :=
  p (Encodable.encode (initial x s.length, s)) = true

private def hasBranch (p x : Bits) : Prop :=
  ∃ y : Baire, ∀ n : ℕ, permitted p x (initial y n)

private lemma closed_projection {S : Set Bits} (hS : AnalyticSet S) :
    ∃ C : Set (Bits × Baire), IsClosed C ∧ ∀ x, x ∈ S ↔ ∃ y, (x, y) ∈ C := by
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, fun _ ↦ by simp⟩
  · refine ⟨{z | z.1 = f z.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
    intro x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact exists_congr fun _ ↦ eq_comm

private lemma coded_closed_projection (C : Set (Bits × Baire)) (hC : IsClosed C) :
    ∃ p : Bits, ∀ x, (∃ y, (x, y) ∈ C) ↔ hasBranch p x := by
  classical
  let p : Bits := fun j ↦ decide (∃ z ∈ C, ∃ n : ℕ,
    Encodable.encode (initial z.1 n, initial z.2 n) = j)
  have hp (x : Bits) (y : Baire) (n : ℕ) :
      permitted p x (initial y n) ↔ ∃ z ∈ C,
        initial z.1 n = initial x n ∧ initial z.2 n = initial y n := by
    have hlen : (initial y n).length = n := by simp [initial]
    unfold permitted
    rw [hlen]
    change (decide (∃ z ∈ C, ∃ k : ℕ,
      Encodable.encode (initial z.1 k, initial z.2 k) =
        Encodable.encode (initial x n, initial y n)) = true) ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨z, hz, k, hk⟩
      have h := Encodable.encode_injective hk
      have he₁ := congrArg Prod.fst h
      have he₂ := congrArg Prod.snd h
      have hkn := congrArg List.length he₁
      simp only [initial, List.length_ofFn] at hkn
      subst k
      exact ⟨z, hz, he₁, he₂⟩
    · rintro ⟨z, hz, h₁, h₂⟩
      exact ⟨z, hz, n, by rw [h₁, h₂]⟩
  refine ⟨p, fun x ↦ ?_⟩
  constructor
  · rintro ⟨y, hxy⟩
    exact ⟨y, fun n ↦ (hp x y n).mpr ⟨(x, y), hxy, rfl, rfl⟩⟩
  · rintro ⟨y, hy⟩
    choose z hz h₁ h₂ using fun n ↦ (hp x y n).mp (hy n)
    have hlim₁ : Tendsto (fun n ↦ (z n).1) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (prefix_eq_at hn (h₁ n)).symm
    have hlim₂ : Tendsto (fun n ↦ (z n).2) atTop (𝓝 y) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (prefix_eq_at hn (h₂ n)).symm
    exact ⟨y, hC.mem_of_tendsto (hlim₁.prodMk_nhds hlim₂) (Eventually.of_forall hz)⟩

private lemma analytic_has_code {S : Set Bits} (hS : AnalyticSet S) :
    ∃ p : Bits, ∀ x, x ∈ S ↔ hasBranch p x := by
  obtain ⟨C, hC, hc⟩ := closed_projection hS
  obtain ⟨p, hp⟩ := coded_closed_projection C hC
  exact ⟨p, fun x ↦ (hc x).trans (hp x)⟩

private lemma bit_eventually (p : Bits) (i : ℕ) :
    ∀ᶠ p' in 𝓝 p, p' i = p i := by
  have hc : Continuous (fun q : Bits ↦ q i) := continuous_apply i
  have ho : IsOpen {b : Bool | b = p i} := isOpen_discrete _
  exact (ho.preimage hc).mem_nhds rfl

private lemma prefix_eventually (p : Bits) (n : ℕ) :
    ∀ᶠ p' in 𝓝 p, initial p' n = initial p n := by
  have h : ∀ᶠ p' in 𝓝 p, ∀ i : Fin n, p' i = p i :=
    Filter.eventually_all.mpr fun i ↦ bit_eventually p i
  exact h.mono fun p' hp ↦ congrArg List.ofFn (funext hp)

private lemma permitted_eventually (p : Bits) (s : List ℕ) :
    ∀ᶠ p' in 𝓝 p, permitted p' p' s ↔ permitted p p s := by
  filter_upwards [prefix_eventually p s.length,
    bit_eventually p (Encodable.encode (initial p s.length, s))] with p' he₁ he₂
  simp only [permitted, he₁, he₂]

private noncomputable def rowsCantor : Rows ≃ₜ cantorSet :=
  cantorSpaceHomeomorphNatToCantorSpace.symm.trans cantorSetHomeomorphNatToBool.symm

private noncomputable def embed (r : Rows) : Interval :=
  ⟨(rowsCantor r).1, cantorSet_subset_unitInterval (rowsCantor r).2⟩

private lemma continuous_embed : Continuous embed :=
  (continuous_subtype_val.comp rowsCantor.continuous).subtype_mk _

private lemma injective_embed : Function.Injective embed := by
  intro r r' h
  exact rowsCantor.injective (Subtype.ext (congrArg (fun x : Interval ↦ (x : ℝ)) h))

private lemma closed_embed_image {s : Set Rows} (hs : IsClosed s) : IsClosed (embed '' s) :=
  (hs.isCompact.image continuous_embed).isClosed

private lemma closed_range_embed : IsClosed (range embed) :=
  (isCompact_range continuous_embed).isClosed

private abbrev Test := (ℕ ⊕ ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ List ℕ)

private noncomputable def bad (p : Bits) : Test → Set Interval
  | .inl (.inl k) => {x | 1 ≤ ((k : ℝ) + 1) * Metric.infDist x (range embed)}
  | .inl (.inr i) => embed '' {r | ∀ j, r i j = false}
  | .inr (.inl (i, j, j')) =>
      if j = j' then ∅ else embed '' {r | r i j = true ∧ r i j' = true}
  | .inr (.inr s) =>
      if permitted p p s then ∅ else embed '' {r | ∀ i : Fin s.length, r i s[i] = true}

private lemma continuous_entry (i j : ℕ) : Continuous (fun r : Rows ↦ r i j) :=
  (continuous_apply j : Continuous (fun b : Bits ↦ b j)).comp
    (continuous_apply i : Continuous (fun r : Rows ↦ r i))

private lemma closed_bad (p : Bits) (t : Test) : IsClosed (bad p t) := by
  classical
  rcases t with (k | i) | (⟨i, j, j'⟩ | s)
  · exact isClosed_le continuous_const (continuous_const.mul (Metric.continuous_infDist_pt _))
  · apply closed_embed_image
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_eq (continuous_entry i j) continuous_const
  · simp only [bad]
    split_ifs
    · exact isClosed_empty
    apply closed_embed_image
    exact (isClosed_eq (continuous_entry i j) continuous_const).inter
      (isClosed_eq (continuous_entry i j') continuous_const)
  · simp only [bad]
    split_ifs
    · exact isClosed_empty
    apply closed_embed_image
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (continuous_entry i s[i]) continuous_const

private lemma bad_eventually (p : Bits) (t : Test) :
    ∀ᶠ p' in 𝓝 p, bad p' t = bad p t := by
  rcases t with (_ | _) | (_ | s)
  · exact Eventually.of_forall fun _ ↦ rfl
  · exact Eventually.of_forall fun _ ↦ rfl
  · exact Eventually.of_forall fun _ ↦ rfl
  · filter_upwards [permitted_eventually p s] with p' h
    simp only [bad, h]

private lemma outside_test {x : Interval} (hx : x ∉ range embed) :
    ∃ k : ℕ, x ∈ bad (fun _ ↦ false) (.inl (.inl k)) := by
  have hd : 0 < Metric.infDist x (range embed) :=
    (closed_range_embed.notMem_iff_infDist_pos ⟨embed (fun _ _ ↦ false), mem_range_self _⟩).mp hx
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / Metric.infDist x (range embed))
  refine ⟨k, ?_⟩
  change 1 ≤ ((k : ℝ) + 1) * Metric.infDist x (range embed)
  have hh := (div_lt_iff₀ hd).mp hk
  linarith

private lemma no_bad_iff (p : Bits) :
    (∃ x : Interval, ∀ t : Test, x ∉ bad p t) ↔ hasBranch p p := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hrange : x ∈ range embed := by
      by_contra h
      obtain ⟨k, hk⟩ := outside_test h
      exact hx (.inl (.inl k)) hk
    obtain ⟨r, rfl⟩ := hrange
    have hr (i : ℕ) : ∃ j, r i j = true := by
      by_contra! h
      apply hx (.inl (.inr i))
      exact ⟨r, fun j ↦ Bool.eq_false_iff.mpr (h j), rfl⟩
    choose y hy using hr
    refine ⟨y, fun n ↦ ?_⟩
    by_contra h
    apply hx (.inr (.inr (initial y n)))
    simp only [bad, if_neg h]
    refine ⟨r, ?_, rfl⟩
    intro i
    change r (i : ℕ)
      ((List.ofFn (fun j : Fin n ↦ y j))[(i : ℕ)]'(by simpa [initial] using i.isLt)) = true
    rw [List.getElem_ofFn]
    exact hy _
  · rintro ⟨y, hy⟩
    let r : Rows := fun i j ↦ decide (y i = j)
    refine ⟨embed r, fun t ht ↦ ?_⟩
    rcases t with (k | i) | (⟨i, j, j'⟩ | s)
    · have he : Metric.infDist (embed r) (range embed) = 0 :=
        Metric.infDist_zero_of_mem (mem_range_self _)
      change 1 ≤ ((k : ℝ) + 1) * Metric.infDist (embed r) (range embed) at ht
      norm_num [he] at ht
    · obtain ⟨r', h, he⟩ := ht
      have hir := injective_embed he
      subst r'
      have := h (y i)
      simp [r] at this
    · simp only [bad] at ht
      split_ifs at ht with h'
      · exact Set.notMem_empty _ ht
      obtain ⟨r', h, he⟩ := ht
      have hir := injective_embed he
      subst r'
      change decide (y i = j) = true ∧ decide (y i = j') = true at h
      simp only [decide_eq_true_eq] at h
      exact h' (h.1.symm.trans h.2)
    · simp only [bad] at ht
      split_ifs at ht with h'
      · exact Set.notMem_empty _ ht
      obtain ⟨r', h, he⟩ := ht
      have hir := injective_embed he
      subst r'
      have hs : initial y s.length = s := by
        calc
          initial y s.length = List.ofFn (fun i : Fin s.length ↦ s[i]) := by
            unfold initial
            apply congrArg List.ofFn
            funext i
            exact of_decide_eq_true (h i)
          _ = s := List.ofFn_getElem
      exact h' (hs ▸ hy s.length)

private noncomputable def testSet (p : Bits) (i : ℕ) : Set Interval :=
  match Encodable.decode (α := Test) i with
  | some t => bad p t
  | none => ∅

private lemma closed_testSet (p : Bits) (i : ℕ) : IsClosed (testSet p i) := by
  unfold testSet
  split
  · exact closed_bad _ _
  · exact isClosed_empty

private lemma testSet_eventually (p : Bits) (i : ℕ) :
    ∀ᶠ p' in 𝓝 p, testSet p' i = testSet p i := by
  unfold testSet
  split
  · exact bad_eventually _ _
  · exact Eventually.of_forall fun _ ↦ rfl

private noncomputable def level (p : Bits) (x : Interval) : ℝ≥0∞ :=
  if h : ∃ i, x ∈ testSet p i then (Nat.find h : ℝ≥0∞) else ⊤

private lemma level_le {p : Bits} {x : Interval} {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    level p x ≤ r ↔ ∃ i : ℕ, (i : ℝ≥0∞) ≤ r ∧ x ∈ testSet p i := by
  classical
  unfold level
  split_ifs with hx
  · constructor
    · exact fun h ↦ ⟨_, h, Nat.find_spec hx⟩
    · rintro ⟨i, hi, hxi⟩
      exact (Nat.cast_le.mpr (Nat.find_min' hx hxi)).trans hi
  · exact ⟨fun h ↦ False.elim (hr (top_le_iff.mp h)),
      fun ⟨i, _, hi⟩ ↦ False.elim (hx ⟨i, hi⟩)⟩

private lemma closed_level (p : Bits) (r : ℝ≥0∞) : IsClosed {x | level p x ≤ r} := by
  classical
  by_cases hr : r = ⊤
  · simp [hr]
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr
  have he : {x | level p x ≤ r} =
      ⋃ i : Fin N, if (↑(i : ℕ) : ℝ≥0∞) ≤ r then testSet p i else ∅ := by
    ext x
    rw [Set.mem_ofPred_eq, level_le hr, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hxi⟩
      have hiN : i < N := by exact_mod_cast (hi.trans_lt hN)
      exact ⟨⟨i, hiN⟩, by simpa [hi] using hxi⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi with hir
      · exact ⟨i, hir, hi⟩
      · exact False.elim (Set.notMem_empty _ hi)
  rw [he]
  exact isClosed_iUnion_of_finite fun i ↦ by split_ifs; exact closed_testSet _ _; exact isClosed_empty

private noncomputable def build (p : Bits) : LSC :=
  ⟨level p, lowerSemicontinuous_iff_isClosed_preimage.mpr (closed_level p)⟩

private lemma build_finite_iff (p : Bits) :
    (∀ x, (build p).1 x ≠ ⊤) ↔ ¬ hasBranch p p := by
  rw [← no_bad_iff]
  classical
  simp only [not_exists, not_forall, not_not]
  apply forall_congr'
  intro x
  change level p x ≠ ⊤ ↔ ∃ t : Test, x ∈ bad p t
  unfold level
  split_ifs with hx
  · obtain ⟨i, hi⟩ := hx
    refine iff_of_true (ENNReal.natCast_ne_top _) ?_
    unfold testSet at hi
    split at hi
    · exact ⟨_, hi⟩
    · exact False.elim (Set.notMem_empty _ hi)
  · refine iff_of_false (not_not_intro rfl) ?_
    rintro ⟨t, ht⟩
    apply hx
    refine ⟨Encodable.encode t, ?_⟩
    simpa [testSet, Encodable.encodek] using ht

private lemma mem_epi_build (p : Bits) (z : Interval × ℝ≥0) :
    z ∈ epi (build p) ↔ ∃ i : ℕ, (i : ℝ≥0∞) ≤ (z.2 : ℝ≥0∞) ∧ z.1 ∈ testSet p i :=
  level_le ENNReal.coe_ne_top

private lemma continuous_build : @Continuous Bits LSC inferInstance epiTopology build := by
  change @Continuous Bits LSC inferInstance (TopologicalSpace.generateFrom _) build
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨U, _, rfl⟩ | ⟨K, hK, rfl⟩)
  · apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨z, hz, hzU⟩
    obtain ⟨i, hi, hzi⟩ := (mem_epi_build p z).mp hz
    filter_upwards [testSet_eventually p i] with p' hp'
    exact ⟨z, (mem_epi_build p' z).mpr ⟨i, hi, hp'.symm ▸ hzi⟩, hzU⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨u, hu⟩ := (hK.image continuous_snd).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt u
    have hlocal : ∀ᶠ p' in 𝓝 p, ∀ i : Fin N, testSet p' i = testSet p i :=
      eventually_all.mpr fun i ↦ testSet_eventually p i
    filter_upwards [hlocal] with p' hp'
    apply Set.disjoint_left.mpr
    intro z hze hzK
    obtain ⟨i, hi, hzi⟩ := (mem_epi_build p' z).mp hze
    have hzbound : z.2 ≤ u := hu ⟨z, hzK, rfl⟩
    have hiN : i < N := by
      have h : (z.2 : ℝ≥0∞) < (N : ℝ≥0∞) := by exact_mod_cast (hzbound.trans_lt hN)
      exact_mod_cast hi.trans_lt h
    have hzp : z ∈ epi (build p) :=
      (mem_epi_build p z).mpr ⟨i, hi, hp' ⟨i, hiN⟩ ▸ hzi⟩
    exact Set.disjoint_left.mp hp hzp hzK

end OMA.EpigraphCodes

open OMA.EpigraphCodes OMA.S_mo_104582
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_104582.main := by
  intro h
  letI : TopologicalSpace LSC := epiTopology
  letI : MeasurableSpace LSC := borel LSC
  letI : BorelSpace LSC := ⟨rfl⟩
  have hc : Continuous build := continuous_build
  let S : Set Bits := {p | ¬ hasBranch p p}
  have he : S = build ⁻¹' {f : LSC | ∀ x, f.1 x ≠ ⊤} := by
    ext p
    exact (build_finite_iff p).symm
  have hS : MeasurableSet S := he ▸ hc.measurable h
  haveI : PolishSpace ↥cantorSet := isClosed_cantorSet.polishSpace
  haveI : PolishSpace Bits := cantorSetHomeomorphNatToBool.symm.isClosedEmbedding.polishSpace
  obtain ⟨p, hcode⟩ := analytic_has_code hS.analyticSet
  have hdiag : ¬ hasBranch p p ↔ hasBranch p p := hcode p
  by_cases hp : hasBranch p p
  · exact (hdiag.mpr hp) hp
  · exact hp (hdiag.mp hp)
