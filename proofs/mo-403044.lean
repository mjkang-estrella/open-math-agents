import OMAStatements.S_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  dsimp only
  constructor
  · rintro ⟨x,y,z⟩ hz
    change x + y + z = 0 at hz
    refine ⟨⟨x,y⟩,?_,?_⟩
    · have h : z = -x-y := by linarith
      rw [h]
    · rintro ⟨u,v⟩ huv
      exact Prod.ext (congrArg Prod.fst huv).symm
        (congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) huv).symm
  · rintro ⟨x,y,z⟩ hsum hn l he
    change x+y+z = 0 at hsum
    have h₁ : z = l*x := congrArg Prod.fst he
    have h₂ : x = l*y := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) he
    have h₃ : y = l*z := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) he
    have hz : z ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at h₃
      rw [h₃,mul_zero] at h₂
      exact hn (by simp [hz,h₃,h₂])
    have hl : l^3 = 1 := by
      have hh : z = l^3*z := by calc
        z = l*(l*(l*z)) := by rw [← h₃,← h₂,← h₁]
        _ = _ := by ring
      exact (mul_right_cancel₀ hz (by simpa using hh.symm : l^3*z = 1*z))
    have hle : l = 1 := by
      have hh : (l-1)*(l^2+l+1) = 0 := by linear_combination hl
      have hp : 0 < l^2+l+1 := by nlinarith [sq_nonneg (l+1/2)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')
    rw [hle,one_mul] at h₁ h₂ h₃
    have h0 : z = 0 := by linarith
    exact hz h0
