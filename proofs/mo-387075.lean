import OMAStatements.S_mo_387075

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hP hPs hQ hQs
  let C := fun x : K => Q (P (Q x))
  have hCs (x y : K) : ⟪C x, y⟫_𝕜 = ⟪x, C y⟫_𝕜 := by
    dsimp [C]
    rw [hQs, hPs, hQs]
  refine ⟨hCs, ⟨?_, ?_⟩⟩
  · intro hC x hx
    have hxC : C (C x) = C x := hC x
    have hp : Q (P x) = C x := by simp [C, hx]
    have hqc : Q (C x) = C x := hQ _
    have h₁ : ⟪P x, P x⟫_𝕜 = ⟪C x, x⟫_𝕜 := calc
      _ = ⟪P (P x), x⟫_𝕜 := (hPs (P x) x).symm
      _ = ⟪P x, Q x⟫_𝕜 := by rw [hP, hx]
      _ = _ := by rw [← hQs, hp]
    have h₂ : ⟪C x, C x⟫_𝕜 = ⟪C x, x⟫_𝕜 := by rw [← hCs (C x) x, hxC]
    have h₃ : ⟪C x, P x⟫_𝕜 = ⟪C x, C x⟫_𝕜 := calc
      _ = ⟪Q (C x), P x⟫_𝕜 := by rw [hqc]
      _ = _ := by rw [hQs, hp]
    have h₄ : ⟪P x, C x⟫_𝕜 = ⟪C x, C x⟫_𝕜 := calc
      _ = ⟪P x, Q (C x)⟫_𝕜 := by rw [hqc]
      _ = _ := by rw [← hQs, hp]
    have hz : ⟪P x - C x, P x - C x⟫_𝕜 = 0 := by
      simp only [inner_sub_left, inner_sub_right, h₃, h₄, h₁, h₂, sub_self, sub_zero]
    exact hp.trans (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := 𝕜)).mp hz)).symm
  · intro h x
    have hx := h (Q x) (hQ x)
    change Q (P (Q (Q (P (Q x))))) = Q (P (Q x))
    simp only [hQ, hx, hP]
