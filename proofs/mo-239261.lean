import OMAStatements.S_mo_239261

open Manifold Set Filter Function OMA.S_mo_239261
open scoped Topology ContDiff Manifold
theorem OMA.solution : type_of% @OMA.S_mo_239261.main := by
  intros
  rename_i I J _ _ _ _ Φ H _ _ hSub hOpen hDense
  have eq : regularPrincipalValues I J Φ H = principalLocus H := by
    ext y
    exact ⟨And.right,fun h => ⟨fun x _ => hSub.isSubmersionAt x,h⟩⟩
  rw [eq]
  refine ⟨hOpen.preimage hSub.contMDiff.continuous,hDense.preimage ?_⟩
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let h := hSub.isSubmersionAt x
  let A := h.domChart.extend I
  let B := h.codChart.extend J
  let P := Prod.fst ∘ h.equiv
  have chart (t) (ht : t ∈ h.domChart.source) : B (Φ t)=P (A t) := by
    have htA : t ∈ A.source := by simpa [A] using ht
    have H := h.writtenInCharts (A.map_source htA)
    change B (Φ (A.symm (A t))) = P (A t) at H
    rwa [A.left_inv htA] at H
  have hs : U ∩ h.domChart.source ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (h.domChart.open_source.mem_nhds h.mem_domChart_source)
  have hA : A '' (U ∩ h.domChart.source) ∈ 𝓝 (A x) :=
    h.domChart.extend_image_nhds_mem_nhds_of_boundaryless h.mem_domChart_source hs
  have hP : P '' (A '' (U ∩ h.domChart.source)) ∈ 𝓝 (B (Φ x)) := by
    rw [chart x h.mem_domChart_source]
    exact (isOpenMap_fst.comp h.equiv.toHomeomorph.isOpenMap).image_mem_nhds hA
  have hB := (h.codChart.continuousAt_extend (I := J) h.mem_codChart_source).preimage_mem_nhds hP
  filter_upwards [hB,h.codChart.open_source.mem_nhds h.mem_codChart_source] with z hz hz'
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := hz
  exact ⟨t,ht.1,B.injOn (by simpa [B] using h.source_subset_preimage_source ht.2) (by simpa [B] using hz') ((chart t ht.2).trans he)⟩
