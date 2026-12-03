import OMAStatements.S_mo_429481

open Matrix OMA.S_mo_429481

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop
  · intro x hx
    have ht (v : Fin 4 → ℝ) : tangentPair x (frame x *ᵥ v) := by
      unfold tangentPair
      simp [Matrix.mulVec, dotProduct,Fin.sum_univ_four,frame]
      constructor
      · linear_combination (-x 0*v 0+x 1*v 1)*hx
      · linear_combination (-x 1*v 0-x 0*v 1)*hx
    refine ⟨ht,?_⟩
    let scale := 1+(x 2)^2
    have hscale : scale ≠ 0 := by dsimp [scale]; positivity
    have hGram : (frame x)ᵀ * frame x = scale • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_six,frame,scale,Matrix.one_apply]
      all_goals first | (ring <;> done) | (linear_combination hx <;> done) | linear_combination (x 0 ^ 2 + x 1 ^ 2 - 1) * hx
    have hInj : Function.Injective (frame x).mulVec := by
      intro u v huv
      have hh := congrArg (frame x)ᵀ.mulVec huv
      simp only [Function.comp_apply, mulVec_mulVec, hGram, smul_mulVec, one_mulVec] at hh
      funext i
      have he : scale*u i = scale*v i := congrFun hh i
      exact mul_left_cancel₀ hscale he
    let N : Matrix (Fin 2) (Fin 6) ℝ :=
      !![x 0,x 1,x 2,0,0,0;0,0,0,x 0,x 1,x 2]
    let normal := N.mulVecLin
    have hN (w : Fin 6 → ℝ) : tangentPair x w ↔ normal w = 0 := by
      unfold tangentPair
      change _ ↔ N.mulVec w = 0
      constructor
      · rintro ⟨h₀,h₁⟩
        funext i
        fin_cases i <;> simp [N,Matrix.mulVec,dotProduct,Fin.sum_univ_six,add_assoc,h₀,h₁]
      · intro h
        have h₀ := congrFun h (0 : Fin 2)
        have h₁ := congrFun h (1 : Fin 2)
        simpa [N,Matrix.mulVec,dotProduct,Fin.sum_univ_six,add_assoc] using And.intro h₀ h₁
    have hnSurj : Function.Surjective normal := by
      intro y
      refine ⟨![x 0*y 0,x 1*y 0,x 2*y 0,x 0*y 1,x 1*y 1,x 2*y 1],?_⟩
      change N.mulVec _ = y
      funext i
      fin_cases i <;> simp [N,Matrix.mulVec,dotProduct,Fin.sum_univ_six]
      · linear_combination y 0*hx
      · linear_combination y 1*hx
    let T := LinearMap.ker normal
    let F : (Fin 4 → ℝ) →ₗ[ℝ] T := (frame x).mulVecLin.codRestrict T
      (fun v => (hN _).mp (ht v))
    have hf : Function.Injective F := fun _ _ h => hInj (congrArg Subtype.val h)
    have hdim : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ T := by
      have hr := normal.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hnSurj,finrank_top] at hr
      simp at hr ⊢
      change 2 + Module.finrank ℝ T = 6 at hr
      omega
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) hdim).mp hf
    intro w hw
    obtain ⟨v,hv⟩ := hsurj ⟨w,(hN w).mp hw⟩
    exact ⟨v,congrArg Subtype.val hv,fun z hz => hInj (hz.trans (congrArg Subtype.val hv).symm)⟩
