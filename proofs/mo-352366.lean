import OMAStatements.S_mo_352366

open OMA.S_mo_352366 WithLp

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  let G : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => toLp 2 (grad src tgt φ)
      map_add' := fun a b => by
        rw [← toLp_add]
        congr 1
        funext e
        simp [grad]
        ring
      map_smul' := fun a b => by
        rw [← toLp_smul]
        congr 1
        funext e
        simp [grad, mul_sub] }
  obtain ⟨v,hv,u,hu,he⟩ := G.range.exists_add_mem_mem_orthogonal (toLp 2 w)
  obtain ⟨φ,rfl⟩ := hv
  refine ⟨ofLp u,grad src tgt φ,?_,⟨φ,rfl⟩,?_⟩
  · intro a
    let ψ : V → ℝ := fun b => if b = a then 1 else 0
    have ho : inner ℝ (G ψ) u = 0 := (Submodule.mem_orthogonal _ _).mp hu _ (LinearMap.mem_range_self _ _)
    change inner ℝ (toLp 2 (grad src tgt ψ)) (toLp 2 (ofLp u)) = 0 at ho
    rw [EuclideanSpace.inner_toLp_toLp] at ho
    rw [show div src tgt (ofLp u) a = dotProduct (ofLp u) (star (grad src tgt ψ)) from ?_]
    · exact ho
    · unfold div dotProduct
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      change (if tgt e = a then ofLp u e else 0) - (if src e = a then ofLp u e else 0) =
        ofLp u e * star ((if tgt e = a then (1:ℝ) else 0) - (if src e = a then 1 else 0))
      split_ifs <;> simp
  · have h := congrArg (ofLp : EuclideanSpace ℝ E → (E → ℝ)) he
    simpa [G, add_comm] using h
