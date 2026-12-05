import OMAStatements.S_arxiv_2610_28446

open OMA.S_arxiv_2610_28446

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446.main := by
  intro ι r T hr hfix hp
  classical
  let S := orientationRelations r
  let f (i : ι) : T →₀ ℚ :=
    if h : i ∈ T then Finsupp.single ⟨i,h⟩ 1
    else if h' : r i ∈ T then -Finsupp.single ⟨r i,h'⟩ 1 else 0
  have hf (i : ι) : f i + f (r i) = 0 := by
    by_cases hi : r i = i
    · simp [f, hi, hfix i hi]
    · by_cases ht : i ∈ T
      · simp [f, ht, (hp i hi).mp ht, hr i]
      · have ht' : r i ∈ T := by
          by_contra h
          exact ht ((hp i hi).mpr h)
        simp [f, ht, ht', hr i]
  let F₀ := Finsupp.linearCombination ℚ f
  have hF : S ≤ LinearMap.ker F₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change F₀ (Finsupp.single i 1 + Finsupp.single (r i) 1) = 0
    simpa [F₀, map_add] using hf i
  let F := S.liftQ F₀ hF
  let q (i : ι) := S.mkQ (Finsupp.single i 1)
  let G := Finsupp.linearCombination ℚ (fun i : T => q i.val)
  have hFq (i : ι) : F (q i) = f i := by simp [F, F₀, q, Submodule.mkQ_apply]
  have hsum (i : ι) : q i + q (r i) = 0 := by
    simp only [q]
    rw [← map_add, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hq (i : ι) (hi : r i = i) : q i = 0 := by
    have hh := hsum i
    rw [hi, ← two_smul ℚ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hG (i : ι) : G (f i) = q i := by
    by_cases ht : i ∈ T
    · simp [G, f, ht]
    · by_cases hrt : r i ∈ T
      · simpa [G, f, ht, hrt] using (eq_neg_of_add_eq_zero_left (hsum i)).symm
      · have he : r i = i := by
          by_contra h
          exact ht ((hp i h).mpr hrt)
        simp [f, ht, hrt, hq i he]
  have hFG : F.comp G = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [show Finsupp.single i c = c • Finsupp.single i (1:ℚ) by simp [Finsupp.smul_single]]
    rw [map_smul, map_smul, show G (Finsupp.single i (1:ℚ)) = q i.val by simp [G], hFq]
    simp [f, i.property]
  have hGF : G.comp F = LinearMap.id := by
    have hg : (G.comp F).comp S.mkQ = S.mkQ := by
      apply Finsupp.lhom_ext
      intro i c
      rw [show Finsupp.single i c = c • Finsupp.single i (1:ℚ) by simp [Finsupp.smul_single]]
      simp only [LinearMap.comp_apply, map_smul]
      change c • G (F (q i)) = c • q i
      rw [hFq, hG]
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := S.mkQ_surjective x
    exact LinearMap.congr_fun hg a
  let e : ((ι →₀ ℚ) ⧸ S) ≃ₗ[ℚ] (T →₀ ℚ) :=
    LinearEquiv.ofLinearMap (re₁₂ := by infer_instance) (re₂₁ := by infer_instance) F G hFG hGF
  refine ⟨e, ?_, hq⟩
  intro i
  change F (q i.val) = _
  rw [hFq]
  simp [f, i.property]
