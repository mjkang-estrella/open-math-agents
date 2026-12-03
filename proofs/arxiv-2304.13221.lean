import OMAStatements.S_arxiv_2304_13221

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hM hC K hK δ hδ
  obtain ⟨C,hCnorm⟩ := hM
  have hC0 : 0 ≤ C := (norm_nonneg (M 0)).trans (hCnorm 0 (show (0 : ℝ) ∈ Ici 0 by simp))
  let S := Icc (0 : ℝ) δ
  let F : S × E → E := fun v => M v.1.1 v.2
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro v
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hp : 0 < C+1 := by linarith
    have ht : Continuous (fun t : S => M t.1 v.2) :=
      (hC v.2).mono (fun _ h => h.1) |>.domRestrict
    obtain ⟨d,hd,hsmall⟩ := Metric.continuousAt_iff.mp ht.continuousAt (ε/2) (by positivity)
    refine ⟨min d (ε/(2*(C+1))),lt_min hd (by positivity),?_⟩
    intro w hw
    have hw₁ : dist w.1 v.1 < d :=
      (le_max_left ..).trans_lt (lt_of_lt_of_le hw (min_le_left ..))
    have hw₂ : dist w.2 v.2 < ε/(2*(C+1)) :=
      (le_max_right ..).trans_lt (lt_of_lt_of_le hw (min_le_right ..))
    have hdiff : dist (M w.1.1 w.2) (M w.1.1 v.2) < ε/2 := by
      rw [dist_eq_norm,← map_sub]
      apply (ContinuousLinearMap.le_opNorm _ _).trans_lt
      have he : ‖w.2-v.2‖ < ε/(2*(C+1)) := by simpa [dist_eq_norm] using hw₂
      have hn := hCnorm w.1.1 w.1.2.1
      calc
        ‖M w.1.1‖ * ‖w.2-v.2‖ ≤ (C+1)*‖w.2-v.2‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C+1)*(ε/(2*(C+1))) := mul_lt_mul_of_pos_left he hp
        _ = ε/2 := by field_simp
    exact (dist_triangle _ (M w.1.1 v.2) _).trans_lt (by
      have hh := hsmall hw₁
      linarith)
  have hS : IsCompact S := isCompact_Icc
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have h := (isCompact_univ.prod hK : IsCompact ((univ : Set S) ×ˢ K)).image hc
  convert h using 1
  ext u
  simp only [mem_iUnion,mem_image,mem_prod,mem_univ,true_and,F]
  constructor
  · rintro ⟨t,ht,x,hx,rfl⟩
    exact ⟨(⟨t,ht⟩,x),hx,rfl⟩
  · rintro ⟨⟨t,x⟩,hx,rfl⟩
    exact ⟨t.1,t.2,x,hx,rfl⟩
