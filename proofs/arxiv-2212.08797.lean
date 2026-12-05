import OMAStatements.S_arxiv_2212_08797

theorem OMA.X_arxiv_2212_08797.pinv_A {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (w : E) :
    OMA.S_arxiv_2212_08797.pseudoinverse A (A w) = (LinearMap.ker A)ᗮ.starProjection w := by
  unfold OMA.S_arxiv_2212_08797.pseudoinverse
  have hr : A.range.starProjection (A w) = A w :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self A w)
  rw [hr]
  set K := LinearMap.ker A with hK
  let z : Kᗮ := ⟨Kᗮ.starProjection w, Submodule.starProjection_apply_mem _ _⟩
  have hz : A z = A w := by
    have h1 := Kᗮ.sub_starProjection_mem_orthogonal w
    rw [Submodule.orthogonal_orthogonal, hK, LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hinj : Function.Injective (fun z : Kᗮ => A z) := by
    intro z1 z2 h
    simp only at h
    have hmem : (z1 : E) - z2 ∈ K := by
      show (z1 : E) - z2 ∈ LinearMap.ker A
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    have hmem2 : (z1 : E) - z2 ∈ Kᗮ := Kᗮ.sub_mem z1.2 z2.2
    have : (z1 : E) - z2 = 0 := by
      have := Submodule.inf_orthogonal_eq_bot K
      have hm : (z1 : E) - z2 ∈ K ⊓ Kᗮ := ⟨hmem, hmem2⟩
      rw [this, Submodule.mem_bot] at hm
      exact hm
    exact Subtype.ext (sub_eq_zero.mp this)
  rw [← hz]
  have := Function.leftInverse_invFun hinj z
  rw [this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797.main := by
  intro E F _ _ _ _ _ _ A b x solution hsol
  have e1 : b - A x = A (solution - x) := by rw [map_sub, hsol]
  rw [e1, OMA.X_arxiv_2212_08797.pinv_A, OMA.X_arxiv_2212_08797.pinv_A]
  set K := LinearMap.ker A
  set y := x - solution with hy
  have hneg : solution - x = -y := by rw [hy]; abel
  rw [hneg, map_neg]
  have hdec := Kᗮ.starProjection_add_starProjection_orthogonal y
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection y Kᗮ
  have : x + -(Kᗮ.starProjection y) - solution = Kᗮᗮ.starProjection y := by
    have : x - solution = y := rfl
    rw [← sub_eq_iff_eq_add'.mpr hdec.symm]
    rw [← this]; abel
  rw [this, hpy]
  ring
