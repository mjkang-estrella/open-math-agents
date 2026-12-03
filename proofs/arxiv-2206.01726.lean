import OMAStatements.S_arxiv_2206_01726

open scoped InnerProductSpace

namespace OMA.X_arxiv_2206_01726

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem dist_proj (K : Submodule ℝ E) (x : E) :
    Metric.infDist x (K : Set E) = ‖x-K.starProjection x‖ := by
  refine le_antisymm ?_ ?_
  · simpa only [dist_eq_norm] using
      (Metric.infDist_le_dist_of_mem (K.starProjection_apply_mem x) :
        Metric.infDist x (K : Set E) ≤ dist x (K.starProjection x))
  · apply (Metric.le_infDist ⟨0,K.zero_mem⟩).mpr
    intro y hy
    rw [dist_eq_norm,Submodule.starProjection_minimal]
    exact ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨y,hy⟩ : K)

private noncomputable def rest (F : Submodule ℝ E) (x : E) : E := Fᗮ.starProjection x

private theorem rest_mem (F : Submodule ℝ E) (x : E) : rest F x ∈ Fᗮ :=
  Fᗮ.starProjection_apply_mem x

private theorem decomp (F : Submodule ℝ E) (x : E) : F.starProjection x + rest F x = x := by
  simp [rest,add_comm]

private theorem dist_sup (F : Submodule ℝ E) (x y : E) :
    Metric.infDist x ((F ⊔ ℝ ∙ y : Submodule ℝ E) : Set E) =
      ‖rest F x - (ℝ ∙ rest F y).starProjection (rest F x)‖ := by
  let S := ℝ ∙ rest F y
  have hS : S ≤ Fᗮ := (Submodule.span_singleton_le_iff_mem _ _).mpr (rest_mem _ _)
  have heq : F ⊔ ℝ ∙ y = F ⊔ S := by
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      rw [← decomp F y]
      exact (F ⊔ S).add_mem ((show F ≤ F ⊔ S from le_sup_left) (F.starProjection_apply_mem y))
        ((show S ≤ F ⊔ S from le_sup_right) (Submodule.mem_span_singleton_self _))
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      change Fᗮ.starProjection y ∈ F ⊔ ℝ ∙ y
      rw [Submodule.starProjection_orthogonal_val]
      exact (F ⊔ ℝ ∙ y).sub_mem ((show ℝ ∙ y ≤ F ⊔ ℝ ∙ y from le_sup_right) (Submodule.mem_span_singleton_self y))
        ((show F ≤ F ⊔ ℝ ∙ y from le_sup_left) (F.starProjection_apply_mem y))
  rw [heq,dist_proj]
  let u := rest F x
  let z := S.starProjection u
  have hz : z ∈ S := S.starProjection_apply_mem u
  have hF : u-z ∈ Fᗮ := Fᗮ.sub_mem (rest_mem F x) (hS hz)
  have hO : u-z ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hOS : u-z ∈ (F ⊔ S)ᗮ := by
    apply ((F ⊔ S).mem_orthogonal _).mpr
    intro a ha
    obtain ⟨f,hf,s,hs,rfl⟩ := Submodule.mem_sup.mp ha
    rw [inner_add_left,Submodule.inner_right_of_mem_orthogonal hf hF,
      Submodule.inner_right_of_mem_orthogonal hs hO,zero_add]
  have hmu : F.starProjection x + z ∈ F ⊔ S :=
    (F ⊔ S).add_mem ((show F ≤ F ⊔ S from le_sup_left) (F.starProjection_apply_mem x)) ((show S ≤ F ⊔ S from le_sup_right) hz)
  have hx : x = (F.starProjection x + z) + (u-z) := by
    calc
      x = F.starProjection x + u := (decomp F x).symm
      _ = _ := by abel
  rw [Submodule.eq_starProjection_of_mem_orthogonal' hmu hOS hx]
  congr 1
  nth_rw 1 [← decomp F x]
  change F.starProjection x + u - (F.starProjection x + z) = u-z
  abel

private theorem res_sq (u v : E) (hv : v ≠ 0) :
    ‖u-(ℝ ∙ v).starProjection u‖^2 * ‖v‖^2 = ‖u‖^2*‖v‖^2 - (⟪v,u⟫_ℝ)^2 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [Submodule.starProjection_singleton,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm u v]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  field_simp
  <;> ring

end OMA.X_arxiv_2206_01726

open OMA.X_arxiv_2206_01726

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F v₁ v₂ hdim
  let F₁ := F ⊔ ℝ ∙ v₁
  have hsplit : F ⊔ Submodule.span ℝ {v₁,v₂} = F₁ ⊔ ℝ ∙ v₂ := by
    rw [Submodule.span_insert,sup_assoc]
  rw [hsplit] at hdim
  have hv₁ : v₁ ∉ F := by
    intro h
    have he : F₁ = F := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
    rw [he] at hdim
    by_cases h₂ : v₂ ∈ F
    · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h₂)] at hdim
      omega
    · rw [Submodule.finrank_sup_span_singleton h₂] at hdim
      omega
  have hv₂ : v₂ ∉ F₁ := by
    intro h
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)] at hdim
    change Module.finrank ℝ ↥(F ⊔ ℝ ∙ v₁) = Module.finrank ℝ F + 2 at hdim
    rw [Submodule.finrank_sup_span_singleton hv₁] at hdim
    omega
  have hw₁ : rest F v₁ ≠ 0 := by
    intro h
    have e := decomp F v₁
    rw [h,add_zero] at e
    exact hv₁ (e ▸ F.starProjection_apply_mem v₁)
  have hw₂ : rest F v₂ ≠ 0 := by
    intro h
    have e := decomp F v₂
    rw [h,add_zero] at e
    exact hv₂ ((show F ≤ F₁ from le_sup_left) (e ▸ F.starProjection_apply_mem v₂))
  have hpos : 0 < Metric.infDist v₂ (F₁ : Set _) := by
    rw [dist_proj,norm_pos_iff,sub_ne_zero]
    exact fun he => hv₂ (he.symm ▸ F₁.starProjection_apply_mem v₂)
  apply (le_div_iff₀ hpos).mpr
  rw [dist_proj,← Submodule.starProjection_orthogonal_val,dist_sup,dist_sup]
  let u := rest F v₁
  let v := rest F v₂
  have he : ‖u‖ * ‖v-(ℝ ∙ u).starProjection v‖ =
      ‖u-(ℝ ∙ v).starProjection u‖ * ‖v‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,mul_comm (‖u‖^2),res_sq v u hw₁,res_sq u v hw₂,
      real_inner_comm u v,mul_comm (‖v‖^2)]
  change ‖u‖ * ‖v-(ℝ ∙ u).starProjection v‖ ≤ ‖u-(ℝ ∙ v).starProjection u‖ * ‖v₂‖
  rw [he]
  exact mul_le_mul_of_nonneg_left (Fᗮ.norm_starProjection_apply_le v₂) (norm_nonneg _)
