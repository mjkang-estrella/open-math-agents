import OMAStatements.S_mo_77549

open Matrix OMA.S_mo_77549

theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A B hA hentries hMP
  rcases hMP with ⟨hABA,hBAB,hAB,hBA⟩
  have hAB' : B.transpose*A.transpose = A*B := (transpose_mul A B).symm.trans hAB
  have hBA' : A.transpose*B.transpose = B*A := (transpose_mul B A).symm.trans hBA
  have hleft : A.transpose*A*B = A.transpose := by
    calc
      _ = A.transpose*(B.transpose*A.transpose) := by rw [hAB',mul_assoc]
      _ = (A*B*A).transpose := by simp only [transpose_mul,mul_assoc]
      _ = _ := congrArg Matrix.transpose hABA
  have hright : A.transpose*B.transpose*B = B := by rw [hBA',hBAB]
  have hproj : (B*A)*A.transpose = A.transpose := by
    calc
      _ = (A*B*A).transpose := by rw [transpose_mul,transpose_mul,← mul_assoc,hBA']
      _ = _ := congrArg Matrix.transpose hABA
  have hmul₁ : B*B.transpose*A.transpose = B := by rw [mul_assoc,hAB',← mul_assoc,hBAB]
  have hmul₂ : (B*B.transpose)*(A.transpose*A*A.transpose) = A.transpose := by
    calc
      _ = (B*B.transpose*A.transpose)*A*A.transpose := by simp only [mul_assoc]
      _ = _ := by rw [hmul₁,hproj]
  dsimp only
  let e : Fin n → ℝ := fun _ => 1
  constructor
  · intro h
    let z := (B.transpose*B) *ᵥ e
    have hze : A.transpose *ᵥ z = B *ᵥ e := by rw [show z=(B.transpose*B)*ᵥe from rfl,mulVec_mulVec,← mul_assoc,hright]
    refine ⟨z,?_,?_⟩
    · change (A.transpose*A*A.transpose) *ᵥ z = A.transpose *ᵥ e
      rw [← mulVec_mulVec,hze,mulVec_mulVec,hleft]
    · change (∑ i, (A.transpose *ᵥ z) i) ≤ _
      rwa [hze]
  · rintro ⟨z,hz,hbound⟩
    have he := congrArg (fun y => (B*B.transpose)*ᵥy) hz
    change (B*B.transpose)*ᵥ((A.transpose*A*A.transpose)*ᵥ z) =
      (B*B.transpose)*ᵥ(A.transpose*ᵥ e) at he
    rw [mulVec_mulVec,mulVec_mulVec,hmul₂,hmul₁] at he
    change (∑ i, (B *ᵥ e) i) ≤ _
    rw [← he]
    exact hbound
