import OMAStatements.S_mo_384536

open MeasureTheory Set OMA.S_mo_384536
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _
  let D (x : X) := edist (f x) (g x)
  let A := {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ}
  let B := {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, D x ≤ δ}
  let C := {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < D x} < δ}
  change ((∀ δ > 0, ∃ K, Good μ f g δ K) → sInf A = (⨆ x,D x) ∧ sInf B = sInf C) ∧
    ∀ δ > 0, (¬ ∃ K, Good μ f g δ K) → sInf A = 0 ∧ δ ≤ sInf B
  have monoGood {δ ε : ℝ≥0∞} {K : Set X} (h : Good μ f g δ K) (hle : δ ≤ ε) : Good μ f g ε K :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le hle⟩
  constructor
  · intro hgood
    constructor
    · apply le_antisymm
      · apply le_of_forall_gt_imp_ge_of_dense
        intro δ hδ
        exact sInf_le (show δ ∈ A from ⟨bot_le.trans_lt hδ,
          fun _ _ x _ => (le_iSup D x).trans hδ.le⟩)
      · apply le_sInf
        intro δ hδ
        obtain ⟨K,hK⟩ := hgood δ hδ.1
        apply iSup_le
        intro x
        have hK' : Good μ f g δ (K ∪ {x}) := by
          refine ⟨hK.1.union isCompact_singleton,?_,?_,?_⟩
          · exact hK.2.1.union_of_isClosed (continuousOn_singleton f x) hK.1.isClosed isClosed_singleton
          · exact hK.2.2.1.union_of_isClosed (continuousOn_singleton g x) hK.1.isClosed isClosed_singleton
          · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans_lt hK.2.2.2
        exact hδ.2 _ hK' x (Or.inr rfl)
    · apply le_antisymm
      · apply le_sInf
        intro δ hδ
        let E := {x | δ < D x}
        have hE : μ E < δ := hδ.2
        have hε : ∃ ε : ℝ≥0∞, 0 < ε ∧ μ E + ε < δ := by
          by_cases htop : δ = ⊤
          · exact ⟨1,by simp,by rw [htop]; exact ENNReal.add_lt_top.mpr ⟨by simpa [htop] using hE,by simp⟩⟩
          · have hr : (μ E).toReal < δ.toReal := (ENNReal.toReal_lt_toReal (ne_top_of_lt hE) htop).mpr hE
            refine ⟨ENNReal.ofReal ((δ.toReal-(μ E).toReal)/2),ENNReal.ofReal_pos.mpr (by linarith),?_⟩
            nth_rw 1 [← ENNReal.ofReal_toReal (ne_top_of_lt hE)]
            rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
            exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [ENNReal.toReal_nonneg (a := μ E)]) htop).mpr (by linarith)
        obtain ⟨ε,hε,hε'⟩ := hε
        obtain ⟨K,hK⟩ := hgood ε hε
        let L := K ∩ {x | D x ≤ δ}
        have hL : IsCompact L := by
          letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.1
          have hcont : Continuous (fun x : K => D x) :=
            continuous_edist.comp ((continuousOn_iff_continuous_domRestrict.mp hK.2.1).prodMk
              (continuousOn_iff_continuous_domRestrict.mp hK.2.2.1))
          have hclosed : IsClosed {x : K | D x ≤ δ} := isClosed_le hcont continuous_const
          have hEq : L = Subtype.val '' {x : K | D x ≤ δ} := by
            ext x
            constructor
            · intro hx
              exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
            · rintro ⟨x,hx,rfl⟩
              exact ⟨x.property,hx⟩
          rw [hEq]
          exact hclosed.isCompact.image continuous_subtype_val
        have hLc : Lᶜ ⊆ E ∪ Kᶜ := by
          intro x hx
          by_cases hxK : x ∈ K
          · left
            change δ < D x
            exact lt_of_not_ge fun h => hx ⟨hxK,h⟩
          · exact Or.inr hxK
        apply sInf_le
        refine ⟨hδ.1,L,⟨hL,hK.2.1.mono inter_subset_left,hK.2.2.1.mono inter_subset_left,?_⟩,
          fun x hx => hx.2⟩
        exact (measure_mono hLc).trans_lt ((measure_union_le E Kᶜ).trans_lt
          ((add_le_add_right hK.2.2.2.le _).trans_lt hε'))
      · apply le_sInf
        intro δ hδ
        obtain ⟨hpos,K,hK,hlim⟩ := hδ
        refine sInf_le ⟨hpos,?_⟩
        exact (measure_mono (show {x | δ < D x} ⊆ Kᶜ from fun x hx hmem =>
          (show δ < D x from hx).not_ge (hlim x hmem))).trans_lt hK.2.2.2
  · intro δ hδ hnone
    constructor
    · apply le_antisymm _ bot_le
      apply le_of_forall_gt_imp_ge_of_dense
      intro ε hε
      have hp : 0 < min δ ε := lt_min hδ hε
      refine (sInf_le (show min δ ε ∈ A from ⟨hp,fun K hK =>
        (hnone ⟨K,monoGood hK (min_le_left _ _)⟩).elim⟩)).trans (min_le_right _ _)
    · apply le_sInf
      intro ε hε
      by_contra! h
      obtain ⟨_,K,hK,_⟩ := hε
      exact hnone ⟨K,monoGood hK h.le⟩
