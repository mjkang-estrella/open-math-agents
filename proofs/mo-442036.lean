import OMAStatements.S_mo_442036

namespace OMA.S_mo_442036

open Set Metric
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

private theorem subset_holomorphicHull {K U : Set M} (h : K ⊆ U) :
    K ⊆ HolomorphicHull (E := E) U K :=
  fun x hx ↦ ⟨h hx, fun _ _ _ hb ↦ hb x hx⟩

private theorem hull_mono_domain {K U V : Set M} (h : U ⊆ V) :
    HolomorphicHull (E := E) U K ⊆ HolomorphicHull (E := E) V K := by
  rintro x ⟨hx, hbound⟩
  exact ⟨h hx, fun f hf b hb ↦ hbound f (hf.mono h) b hb⟩

private theorem stein_of_convex_subopen {U V : Set M} (hU : IsSteinOpen (E := E) U)
    (hV : IsOpen V) (hVU : V ⊆ U)
    (hconvex : ∀ K ⊆ V, IsCompact K →
      IsCompact (closure (HolomorphicHull (E := E) V K)) ∧
      closure (HolomorphicHull (E := E) V K) ⊆ V) :
    IsSteinOpen (E := E) V := by
  refine ⟨hV, hconvex, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨f, hf, hsep⟩ := hU.2.2.1 x (hVU hx) y (hVU hy) hxy
    exact ⟨f, hf.mono hVU, hsep⟩
  · intro x hx
    obtain ⟨g, e, hg, he, hxe, heq⟩ := hU.2.2.2 x (hVU hx)
    exact ⟨g, e, hg.mono hVU, he, hxe, heq.mono (inter_subset_inter Subset.rfl hVU)⟩

private theorem stein_inter {U V : Set M} (hU : IsSteinOpen (E := E) U)
    (hV : IsSteinOpen (E := E) V) : IsSteinOpen (E := E) (U ∩ V) := by
  apply stein_of_convex_subopen hU (hU.1.inter hV.1) inter_subset_left
  intro K hK hcompact
  obtain ⟨hcompactU, hhU⟩ := hU.2.1 K (hK.trans inter_subset_left) hcompact
  have hhV := (hV.2.1 K (hK.trans inter_subset_right) hcompact).2
  have hleft := closure_mono (hull_mono_domain (E := E) (K := K)
    (inter_subset_left : U ∩ V ⊆ U))
  have hright := closure_mono (hull_mono_domain (E := E) (K := K)
    (inter_subset_right : U ∩ V ⊆ V))
  exact ⟨hcompactU.of_isClosed_subset isClosed_closure hleft,
    subset_inter (hleft.trans hhU) (hright.trans hhV)⟩

private theorem stein_finset_inter {ι : Type*}
    (hX : IsSteinOpen (E := E) (univ : Set M)) (s : Finset ι) (V : ι → Set M)
    (hV : ∀ i ∈ s, IsSteinOpen (E := E) (V i)) :
    IsSteinOpen (E := E) (⋂ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | @insert i s hi ih =>
    convert stein_inter (hV i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hV j (Finset.mem_insert_of_mem hj))) using 1
    ext x
    simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
    exact ⟨fun h ↦ ⟨h i (Or.inl rfl), fun j hj ↦ h j (Or.inr hj)⟩,
      fun h j hj ↦ hj.elim (fun e ↦ e ▸ h.1) (h.2 j)⟩

private theorem compact_strict_bound {K : Set M} {g : M → ℝ} {c : ℝ}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hlt : ∀ x ∈ K, g x < c) :
    ∃ d < c, ∀ x ∈ K, g x ≤ d := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hg
    exact ⟨g x, hlt x hx, fun _ hy ↦ hmax hy⟩
  · exact ⟨c - 1, by linarith, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

private theorem stein_shrink [T2Space M] [RegularSpace M] [LocallyCompactSpace M]
    {K U : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsSteinOpen (E := E) U) :
    ∃ P, IsSteinOpen (E := E) P ∧ K ⊆ P ∧ closure P ⊆ U ∧ IsCompact (closure P) := by
  classical
  obtain ⟨hc, hcontained⟩ := hU.2.1 K hKU hK
  obtain ⟨W, hW, hHW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hc hU.1 hcontained
  have hKW : K ⊆ W := (subset_holomorphicHull (E := E) hKU).trans
    (subset_closure.trans hHW)
  let B : Set M := closure W \ W
  have hBc : IsCompact B := hWc.diff hW
  have hsep : ∀ z : B, ∃ (f : M → ℂ) (c : ℝ),
      MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ)) f U ∧
      (∀ x ∈ K, ‖f x‖ < c) ∧ c < ‖f z‖ := by
    intro z
    have hzU : (z : M) ∈ U := hWU z.property.1
    have hzH : (z : M) ∉ HolomorphicHull (E := E) U K :=
      fun hz ↦ z.property.2 (hHW (subset_closure hz))
    have hn : ¬ ∀ (f : M → ℂ),
        MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ)) f U →
        ∀ d : ℝ, (∀ x ∈ K, ‖f x‖ ≤ d) → ‖f z‖ ≤ d :=
      fun h ↦ hzH ⟨hzU, h⟩
    push Not at hn
    obtain ⟨f, hf, d, hd, hz⟩ := hn
    obtain ⟨c, hdc, hcz⟩ := exists_between hz
    exact ⟨f, c, hf, fun x hx ↦ (hd x hx).trans_lt hdc, hcz⟩
  choose f c hf hKf hz using hsep
  let bad (z : B) : Set M := U ∩ {x | c z < ‖f z x‖}
  let good (z : B) : Set M := U ∩ {x | ‖f z x‖ < c z}
  have hbad (z : B) : IsOpen (bad z) :=
    (hf z).continuousOn.norm.isOpen_inter_preimage hU.1 isOpen_Ioi
  have hgood (z : B) : IsOpen (good z) :=
    (hf z).continuousOn.norm.isOpen_inter_preimage hU.1 isOpen_Iio
  obtain ⟨s, hs⟩ := hBc.elim_finite_subcover bad hbad (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hWU hx.1, hz ⟨x, hx⟩⟩)
  let P : Set M := W ∩ ⋂ z ∈ s, good z
  have hPW : P ⊆ W := inter_subset_left
  have hPU : closure P ⊆ U := (closure_mono hPW).trans hWU
  have hPc : IsCompact (closure P) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono hPW)
  have hPo : IsOpen P := hW.inter (isOpen_biInter_finset fun z _ ↦ hgood z)
  have hKP : K ⊆ P := by
    intro x hx
    exact ⟨hKW hx, mem_iInter₂.mpr fun z _ ↦ ⟨hKU hx, hKf z x hx⟩⟩
  refine ⟨P, ?_, hKP, hPU, hPc⟩
  apply stein_of_convex_subopen hU hPo (subset_closure.trans hPU)
  intro L hLP hLc
  let H := HolomorphicHull (E := E) P L
  have hHP : H ⊆ P := fun _ hx ↦ hx.1
  have hHWc : closure H ⊆ closure W := closure_mono (hHP.trans hPW)
  have hHU : closure H ⊆ U := hHWc.trans hWU
  refine ⟨hWc.of_isClosed_subset isClosed_closure hHWc, ?_⟩
  have htight (z : B) (hzs : z ∈ s) : ∀ x ∈ closure H, ‖f z x‖ < c z := by
    have hfd := (hf z).continuousOn.norm
    obtain ⟨d, hd, hLd⟩ := compact_strict_bound hLc
      (hfd.mono (hLP.trans (subset_closure.trans hPU)))
      (fun x hx ↦ (mem_iInter₂.mp (hLP hx).2 z hzs).2)
    intro x hx
    have hHle : ∀ y ∈ H, ‖f z y‖ ≤ d := fun y hy ↦
      hy.2 (f z) ((hf z).mono (subset_closure.trans hPU)) d hLd
    exact (le_on_closure hHle (hfd.mono hHU) continuousOn_const hx).trans_lt hd
  intro x hx
  refine ⟨?_, mem_iInter₂.mpr fun z hz ↦ ⟨hHU hx, htight z hz x hx⟩⟩
  by_contra hxW
  obtain ⟨z, hz, hxbad⟩ := mem_iUnion₂.mp (hs ⟨hHWc hx, hxW⟩)
  exact (not_lt_of_ge (htight z hz x hx).le) hxbad.2

private theorem family_to_basis [T2Space M] [RegularSpace M] [LocallyCompactSpace M]
    {K : Set M} (hX : IsSteinOpen (E := E) (univ : Set M)) (hK : IsCompact K)
    (hfamily : SteinFamilyIntersection (E := E) K) :
    SteinNeighborhoodBasis (E := E) K := by
  classical
  obtain ⟨F, hF, hKF⟩ := hfamily
  intro V hVo hKV
  obtain ⟨W₀, hW₀, hKW₀, _, hW₀c⟩ := stein_shrink hK (subset_univ K) hX
  have hshrink : ∀ U : F, ∃ W, IsSteinOpen (E := E) W ∧ K ⊆ W ∧ closure W ⊆ U := by
    intro U
    have hKU : K ⊆ (U : Set M) := by
      rw [hKF]
      exact sInter_subset_of_mem U.property
    obtain ⟨W, hW, hKW, hWU, _⟩ := stein_shrink hK hKU (hF U U.property)
    exact ⟨W, hW, hKW, hWU⟩
  choose W hW hKW hWU using hshrink
  have hcover : closure W₀ \ V ⊆ ⋃ U : F, (closure (W U))ᶜ := by
    intro x hx
    have hxK : x ∉ K := fun hk ↦ hx.2 (hKV hk)
    have hxF : x ∉ ⋂₀ F := by rwa [← hKF]
    simp only [mem_sInter, not_forall] at hxF
    obtain ⟨U, hU, hxu⟩ := hxF
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, fun hxw ↦ hxu (hWU ⟨U, hU⟩ hxw)⟩
  obtain ⟨s, hs⟩ := (hW₀c.diff hVo).elim_finite_subcover
    (fun U ↦ (closure (W U))ᶜ) (fun _ ↦ isClosed_closure.isOpen_compl) hcover
  refine ⟨W₀ ∩ ⋂ U ∈ s, W U, stein_inter hW₀ (stein_finset_inter hX s W
    (fun U _ ↦ hW U)), ?_, ?_⟩
  · intro x hx
    exact ⟨hKW₀ hx, mem_iInter₂.mpr fun U _ ↦ hKW U hx⟩
  · intro x hx
    by_contra hxv
    obtain ⟨U, hUs, hxout⟩ := mem_iUnion₂.mp (hs ⟨subset_closure hx.1, hxv⟩)
    exact hxout (subset_closure (mem_iInter₂.mp hx.2 U hUs))

private theorem basis_to_sequence {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace M] [ChartedSpace E M] {K : Set M}
    (hX : IsSteinOpen (E := E) (univ : Set M)) (hK : IsClosed K)
    (hB : SteinNeighborhoodBasis (E := E) K) : SteinSequenceIntersection (E := E) K := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have rpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hchoose : ∀ n, ∃ W, IsSteinOpen (E := E) W ∧ K ⊆ W ∧ W ⊆ thickening (r n) K :=
    fun n ↦ hB _ isOpen_thickening (self_subset_thickening (rpos n) _)
  choose W hW hKW hsub using hchoose
  let V (n : ℕ) : Set M := ⋂ i ∈ Finset.range (n + 1), W i
  have hKV (n : ℕ) : K ⊆ V n := fun x hx ↦ mem_iInter₂.mpr fun i _ ↦ hKW i hx
  have hVW (n : ℕ) : V n ⊆ W n :=
    fun _ hx ↦ mem_iInter₂.mp hx n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  refine ⟨V, ?_, fun n ↦ stein_finset_inter hX _ W (fun i _ ↦ hW i), ?_⟩
  · intro i j hij x hx
    refine mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx k ?_
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hij))
  · apply Subset.antisymm (subset_iInter hKV)
    intro x hx
    rw [← hK.closure_eq, closure_eq_iInter_thickening]
    refine mem_iInter₂.mpr fun δ hδ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact thickening_mono hn.le K (hsub n (hVW n (mem_iInter.mp hx n)))

private theorem sequence_to_family {K : Set M} (h : SteinSequenceIntersection (E := E) K) :
    SteinFamilyIntersection (E := E) K := by
  obtain ⟨V, _, hV, hK⟩ := h
  refine ⟨range V, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hV n
  · simpa only [sInter_range] using hK

end OMA.S_mo_442036

open OMA.S_mo_442036

theorem OMA.solution : type_of% @OMA.S_mo_442036.main := by
  intro E M _ _ _ _ _ _ _ hX K hK
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have h₁ := basis_to_sequence hX hK.isClosed
  have h₂ : SteinSequenceIntersection (E := E) K → SteinFamilyIntersection (E := E) K :=
    sequence_to_family
  have h₃ := family_to_basis hX hK
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩
