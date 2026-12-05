import OMAStatements.S_mo_434956

open OMA.S_mo_434956 Set Filter in
open scoped Topology ContDiff in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_434956.main := by
  intro E _ _ _ F _ _ _ f a hf hsurj hker
  let D := fderiv ℝ f a
  let K := D.ker
  obtain ⟨P, hP⟩ := hker
  let L := D.prod P
  have hLker : L.ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have he : L x = 0 := hx
    have hD : D x = 0 := congrArg Prod.fst he
    have hPx : P x = 0 := congrArg Prod.snd he
    have hPK : P x = (⟨x, hD⟩ : K) := hP ⟨x, hD⟩
    exact (Submodule.mem_bot ℝ).mpr (congrArg Subtype.val (hPK.symm.trans hPx))
  have hLrange : L.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y, z⟩
    obtain ⟨x, hx⟩ := hsurj y
    let k : K := z - P x
    refine ⟨x + (k : E), Prod.ext ?_ ?_⟩
    · change D (x + (k : E)) = y
      rw [map_add, hx, show D (k : E) = 0 from k.property, add_zero]
    · change P (x + (k : E)) = z
      rw [map_add, hP k]
      dsimp only [k]
      exact add_sub_cancel ..
  let e := ContinuousLinearEquiv.ofBijective L hLker hLrange
  let G (x : E) := (f x - f a, P (x - a))
  let g (x : E) : E := e.symm (G x)
  have hg₀ : g a = 0 := by simp [g, G]
  have hg : ContDiff ℝ 1 g := by
    apply e.symm.toContinuousLinearMap.contDiff.comp
    exact (hf.sub contDiff_const).prodMk (P.contDiff.comp (contDiff_id.sub contDiff_const))
  have hfd : HasFDerivAt f D a := hf.contDiffAt.differentiableAt_one.hasFDerivAt
  have hGd : HasFDerivAt G L a :=
    hfd.sub_const (f a) |>.prodMk (P.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a))
  let ident : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hgd : HasFDerivAt g (ident : E →L[ℝ] E) a := by
    have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp a hGd
    have he : e.symm.toContinuousLinearMap.comp L = (ident : E →L[ℝ] E) := by
      ext x
      exact e.symm_apply_apply x
    rwa [he] at h
  have hlevel (x : E) : x ∈ f ⁻¹' {f a} ↔ g x ∈ K := by
    have he : D (g x) = f x - f a := congrArg Prod.fst (e.apply_symm_apply (G x))
    change f x = f a ↔ D (g x) = 0
    rw [he, sub_eq_zero]
  have hne : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let φ₀ := hg.contDiffAt.toOpenPartialHomeomorph g hgd hne
  have ha₀ : a ∈ φ₀.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgd hne
  have hzero₀ : 0 ∈ φ₀.target := by
    rw [← hg₀]
    exact φ₀.map_source ha₀
  have hback : φ₀.symm 0 = a := by
    rw [← hg₀]
    exact φ₀.left_inv ha₀
  have hdiff : ContDiffAt ℝ 1 φ₀.symm 0 := by
    rw [← hg₀]
    exact hg.contDiffAt.to_localInverse hgd hne
  have hψd : HasFDerivAt φ₀.symm (ContinuousLinearMap.id ℝ E) 0 := by
    rw [← hg₀]
    exact (hg.contDiffAt.hasStrictFDerivAt' hgd hne).to_localInverse.hasFDerivAt
  obtain ⟨V, hV, hVdiff⟩ := hdiff.contDiffOn (le_refl 1) (by norm_num)
  obtain ⟨O, hOV, hO, h0O⟩ := mem_nhds_iff.mp hV
  let φ := (φ₀.symm.restrOpen O hO).symm
  have hφ_target : φ.target = φ₀.target ∩ O := rfl
  have hzero : 0 ∈ φ.target := ⟨hzero₀, h0O⟩
  have ha : a ∈ φ.source := by
    have h := φ.map_target hzero
    change φ₀.symm 0 ∈ φ.source at h
    rwa [hback] at h
  have hφ_diff : ContDiffOn ℝ 1 φ.symm φ.target := by
    change ContDiffOn ℝ 1 φ₀.symm φ.target
    rw [hφ_target]
    exact hVdiff.mono (inter_subset_right.trans hOV)
  refine ⟨⟨rfl, φ, K, ha, hg.contDiffOn, hφ_diff, ?_, fun x _ => hlevel x, ?_⟩, ?_⟩
  · exact ⟨P, hP⟩
  · change (K : Set E) = fderiv ℝ g a ⁻¹' (K : Set E)
    rw [hgd.fderiv]
    rfl
  · ext v
    constructor
    · rintro ⟨ε, γ, hε, _, hγ, hγ₀, hγd⟩
      have hfd' : HasFDerivAt f D (γ 0) := hγ₀.symm ▸ hfd
      have hd := hfd'.comp_hasDerivAt 0 hγd
      have heq : (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => f a := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
        exact hγ t ht
      have hz := (hasDerivAt_const (0 : ℝ) (f a)).congr_of_eventuallyEq heq
      exact hd.deriv.symm.trans hz.deriv
    · intro hv
      let line (t : ℝ) := t • v
      have hline : ContDiff ℝ 1 line := contDiff_id.smul contDiff_const
      have hcont : Continuous line := hline.continuous
      have hop : IsOpen (line ⁻¹' φ.target) := φ.open_target.preimage hcont
      have h0 : (0 : ℝ) ∈ line ⁻¹' φ.target := by simpa [line] using hzero
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds h0)
      have hmaps : MapsTo line (Ioo (-ε) ε) φ.target := by
        intro t ht
        apply hball
        simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht
      refine ⟨ε, φ.symm ∘ line, hε, hφ_diff.comp hline.contDiffOn hmaps, ?_, ?_, ?_⟩
      · intro t ht
        have ht' := hmaps ht
        apply (hlevel (φ.symm (line t))).mpr
        have he : g (φ.symm (line t)) = line t := φ.right_inv ht'
        rw [he]
        exact K.smul_mem t hv
      · change φ₀.symm (line 0) = a
        simpa [line] using hback
      · have hl : HasDerivAt line v 0 := by
          simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const v
        have hp : HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ E) (line 0) := by
          change HasFDerivAt φ₀.symm (ContinuousLinearMap.id ℝ E) (line 0)
          simpa [line] using hψd
        simpa using hp.comp_hasDerivAt 0 hl
