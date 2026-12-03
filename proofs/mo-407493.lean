import OMAStatements.S_mo_407493

namespace OMA.Inertia407493

open MeasureTheory InnerProductSpace Module.End
open scoped InnerProductSpace
open OMA.S_mo_407493

noncomputable section

private lemma dimension : Module.finrank ℝ E = 4 := by simp [E]

private lemma rank_integrable (μ : Measure E) (h : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    Integrable (fun x : E => rankOne ℝ x x) μ := by
  refine h.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hcont : Continuous (fun x : E => rankOne ℝ x x) :=
      ((rankOne ℝ : E →L[ℝ] E →L⋆[ℝ] E →L[ℝ] E).continuous.clm_apply continuous_id)
    exact hcont.aestronglyMeasurable
  · simp [pow_two]

private lemma inner_moment {μ : Measure E} (h : Integrable (fun x : E => ‖x‖ ^ 2) μ)
    (y z : E) : ⟪z, SecondMoment μ y⟫_ℝ = ∫ x, ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ ∂μ := by
  have hi := rank_integrable μ h
  let l := (innerSL ℝ z).comp (ContinuousLinearMap.apply ℝ E y)
  change l (∫ x, rankOne ℝ x x ∂μ) = _
  rw [← l.integral_comp_comm hi]
  congr 1
  funext x
  simp [l, rankOne_apply, real_inner_comm z x]

private lemma symmetric_moment {μ : Measure E}
    (h : Integrable (fun x : E => ‖x‖ ^ 2) μ) : (SecondMoment μ).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪SecondMoment μ x, y⟫_ℝ = ⟪x, SecondMoment μ y⟫_ℝ
  rw [real_inner_comm y (SecondMoment μ x), inner_moment h, inner_moment h]
  simp only [mul_comm]

private lemma moment_commutes {μ : Measure E}
    (h : Integrable (fun x : E => ‖x‖ ^ 2) μ) (g : OrthogonalGroup)
    (hg : Measure.map g μ = μ) (y : E) :
    SecondMoment μ (g y) = g (SecondMoment μ y) := by
  apply ext_inner_left (𝕜 := ℝ)
  intro z
  obtain ⟨z, rfl⟩ := g.surjective z
  rw [g.inner_map_map, inner_moment h, inner_moment h]
  let f (x : E) : ℝ := ⟪x, g y⟫_ℝ * ⟪x, g z⟫_ℝ
  have hm : MeasurePreserving g μ μ := ⟨g.continuous.measurable, hg⟩
  calc
    (∫ x, f x ∂μ) = ∫ x, f (g x) ∂μ := by
      calc
        (∫ x, f x ∂μ) = ∫ x, f x ∂(Measure.map g μ) := by rw [hg]
        _ = _ := integral_map hm.measurable.aemeasurable (by unfold f; fun_prop)
    _ = ∫ x, ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ ∂μ := by
      simp only [f, g.inner_map_map]

private lemma preserves_orthogonal (G : Subgroup OrthogonalGroup) {W : Submodule ℝ E}
    (hW : Preserves G W) : Preserves G Wᗮ := by
  intro g x hx
  refine (W.mem_orthogonal _).2 fun y hy => ?_
  have hy' := hW g⁻¹ y hy
  have he := (W.mem_orthogonal _).1 hx _ hy'
  let e : OrthogonalGroup := g
  change ⟪e.symm y, x⟫_ℝ = 0 at he
  change ⟪y, e x⟫_ℝ = 0
  calc
    ⟪y, e x⟫_ℝ = ⟪e (e.symm y), e x⟫_ℝ := by rw [e.apply_symm_apply]
    _ = ⟪e.symm y, x⟫_ℝ := e.inner_map_map _ _
    _ = 0 := he

private lemma invariant_nonzero_top (G : Subgroup OrthogonalGroup)
    (hG : ∀ W : Submodule ℝ E, (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) →
      ¬ Preserves G W) {W : Submodule ℝ E} (hW : Preserves G W) (h0 : W ≠ ⊥) :
    W = ⊤ := by
  by_contra ht
  have hlow : 0 < Module.finrank ℝ W := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h0 with ⟨x, hx, hx0⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, by simpa using hx0⟩
  have hhigh : Module.finrank ℝ W < 4 := by
    simpa [dimension] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  by_cases h₁ : Module.finrank ℝ W = 1
  · exact hG W (Or.inl h₁) hW
  by_cases h₂ : Module.finrank ℝ W = 2
  · exact hG W (Or.inr h₂) hW
  have he := W.finrank_add_finrank_orthogonal
  exact hG Wᗮ (Or.inl (by rw [dimension] at he; omega)) (preserves_orthogonal G hW)

private lemma forces_of_no_subspace (G : Subgroup OrthogonalGroup)
    (hG : ∀ W : Submodule ℝ E, (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) →
      ¬ Preserves G W) : ForcesIsotropicInertia G := by
  intro μ _ hμ _ hInv
  let T := (SecondMoment μ).toLinearMap
  have hT : T.IsSymmetric := symmetric_moment hμ
  let c : ℝ := hT.eigenvalues dimension 0
  let W := eigenspace T c
  have h₀ : W ≠ ⊥ := hT.hasEigenvalue_eigenvalues dimension 0
  have hW : Preserves G W := by
    intro g x hx
    change (g : OrthogonalGroup) x ∈ eigenspace T c
    change x ∈ eigenspace T c at hx
    rw [mem_eigenspace_iff] at hx ⊢
    change SecondMoment μ ((g : OrthogonalGroup) x) = c • (g : OrthogonalGroup) x
    rw [moment_commutes hμ (g : OrthogonalGroup) (hInv g)]
    change (g : OrthogonalGroup) (T x) = _
    rw [hx, map_smul]
  have ht := invariant_nonzero_top G hG hW h₀
  refine ⟨c, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ W := by simp [ht]
  exact mem_eigenspace_iff.mp hx

private def orbitMeasure (G : Subgroup OrthogonalGroup) [Fintype G] (v : E) : Measure E :=
  ∑ g : G, (Measure.dirac ((g : OrthogonalGroup) v) + Measure.dirac (-(g : OrthogonalGroup) v))

private lemma integrable_atoms {F : Type*} [NormedAddCommGroup F]
    (G : Subgroup OrthogonalGroup) [Fintype G] (v : E) (f : E → F) :
    Integrable f (orbitMeasure G v) := by
  apply integrable_finsetSum_measure.mpr
  intro g _
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private lemma orbit_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : Subgroup OrthogonalGroup) [Fintype G] (v : E) (f : E → F) :
    ∫ x, f x ∂(orbitMeasure G v) =
      ∑ g : G, (f ((g : OrthogonalGroup) v) + f (-(g : OrthogonalGroup) v)) := by
  unfold orbitMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro g _
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    rw [integral_dirac, integral_dirac]
  · intro g _
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private lemma orbit_invariant (G : Subgroup OrthogonalGroup) [Fintype G] (v : E) (g : G) :
    Measure.map (g : OrthogonalGroup) (orbitMeasure G v) = orbitMeasure G v := by
  have hm := (g : OrthogonalGroup).continuous.measurable
  unfold orbitMeasure
  rw [← Measure.mapₗ_apply_of_measurable hm, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_)
  intro h
  rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_add _ _ hm]
  rw [Measure.map_dirac' hm, Measure.map_dirac' hm, map_neg]
  rfl

private lemma not_forces_of_subspace (G : Subgroup OrthogonalGroup) [Fintype G]
    {W : Submodule ℝ E} (hW : Preserves G W)
    (hDim : Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) :
    ¬ ForcesIsotropicInertia G := by
  intro hForce
  have h0 : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hDim
    omega
  have h1 : Wᗮ ≠ ⊥ := by
    intro h
    have he := W.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, dimension] at he
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  let μ := orbitMeasure G v
  letI : IsFiniteMeasure μ := by
    unfold μ orbitMeasure
    infer_instance
  have hi : Integrable (fun x : E => ‖x‖ ^ 2) μ := integrable_atoms G v _
  obtain ⟨c, hc⟩ := hForce μ hi (by simp [μ, orbit_integral]) (orbit_invariant G v)
  have hzero : ⟪w, SecondMoment μ w⟫_ℝ = 0 := by
    rw [inner_moment hi, orbit_integral]
    apply Finset.sum_eq_zero
    intro g _
    have he : ⟪(g : OrthogonalGroup) v, w⟫_ℝ = 0 :=
      W.inner_right_of_mem_orthogonal (hW g v hv) hw
    simp [he]
  have hc0 : c = 0 := by
    rw [hc] at hzero
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (real_inner_self_pos.mpr hw0).ne'
  have hpos : 0 < ⟪v, SecondMoment μ v⟫_ℝ := by
    rw [inner_moment hi, orbit_integral]
    apply Finset.sum_pos'
    · intro g _
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      change 0 < ⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ + ⟪-v, v⟫_ℝ * ⟪-v, v⟫_ℝ
      have h := real_inner_self_pos.mpr hv0
      exact add_pos_of_pos_of_nonneg (mul_pos h h) (mul_self_nonneg _)
  simpa [hc, hc0] using hpos

end

end OMA.Inertia407493

open OMA.S_mo_407493 OMA.Inertia407493 in
theorem OMA.solution : type_of% @OMA.S_mo_407493.main := by
  intro G _
  classical
  letI := Fintype.ofFinite G
  refine ⟨fun h W hDim hW => not_forces_of_subspace G hW hDim h, forces_of_no_subspace G⟩
