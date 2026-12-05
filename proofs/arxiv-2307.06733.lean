import OMAStatements.S_arxiv_2307_06733

open OMA.S_arxiv_2307_06733 Set Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hOpt
  have cond (α : ℝ) (hα : 0 ≤ α) :
      worstValue A b c α = optimalValue A b ((1+α) • c) ∧
        optimalValue A b ((1+α) • c) = (((1+α)*dotProduct c x : ℝ) : EReal) := by
    let d := (1+α) • c
    let box : Set (Fin n → ℝ) := {d | ∀ i, c i - α*c i ≤ d i ∧ d i ≤ c i+α*c i}
    have hd (i : Fin n) : d i = (1+α)*c i := rfl
    have hbox : d ∈ box := by
      intro i
      rw [hd]
      constructor <;> nlinarith [mul_nonneg hα (hc i)]
    have hle (y : Fin n → ℝ) : dotProduct d y = (1+α)*dotProduct c y := by
      unfold dotProduct
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hd]; ring
    have opt : optimalValue A b d = ((dotProduct d x : ℝ) : EReal) := by
      apply le_antisymm
      · exact sInf_le ⟨x,hx,rfl⟩
      · apply le_sInf
        rintro _ ⟨y,hy,rfl⟩
        rw [EReal.coe_le_coe_iff, hle, hle]
        exact mul_le_mul_of_nonneg_left (hOpt y hy) (by linarith)
    have ord (e : Fin n → ℝ) (he : e ∈ box) : optimalValue A b e ≤ optimalValue A b d := by
      have he' : optimalValue A b e ≤ ((dotProduct e x : ℝ) : EReal) := sInf_le ⟨x,hx,rfl⟩
      refine he'.trans ?_
      rw [opt,EReal.coe_le_coe_iff]
      unfold dotProduct
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (hx.2 i)
      rw [hd]
      linarith [(he i).2]
    refine ⟨le_antisymm (sSup_le ?_) (le_sSup ⟨d,hbox,rfl⟩), ?_⟩
    · rintro _ ⟨e,he,rfl⟩
      exact ord e he
    · rw [opt, hle]
  have H (α : ℝ) (hα : 0 ≤ α) :
      worstValue A b c α = (optimalValue A b ((1+α) • c)) ∧
      worstValue A b c α = (((1+α)*dotProduct c x : ℝ) : EReal) := by
    obtain ⟨e₁,e₂⟩ := cond α hα
    exact ⟨e₁,e₁.trans e₂⟩
  refine ⟨H,?_⟩
  have hDer : HasDerivAt (fun α : ℝ => (1+α)*dotProduct c x) (dotProduct c x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (dotProduct c x)
  apply hDer.hasDerivWithinAt.congr
  · intro α hα
    simpa only [EReal.toReal_coe] using congrArg EReal.toReal (H α hα).2
  · have e := congrArg EReal.toReal (H 0 le_rfl).2
    simpa only [EReal.toReal_coe] using e
