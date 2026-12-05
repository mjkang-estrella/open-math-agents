import OMAStatements.S_mo_287826

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n a b θ C hC x
  let α := θ ⬝ᵥ C⁻¹.mulVec a
  let β := θ ⬝ᵥ C⁻¹.mulVec b
  let s := θ ⬝ᵥ x
  change (a - Real.exp s • b - C.mulVec x = 0) ↔
    ∃ w : ℝ, w * Real.exp w = β * Real.exp α ∧
      x = C⁻¹.mulVec (a - Real.exp (α - w) • b)
  have scalar (t : ℝ) :
      θ ⬝ᵥ C⁻¹.mulVec (a - Real.exp t • b) = α - Real.exp t * β := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, α, β]
  constructor
  · intro hx
    have hv := congrArg (fun y => C⁻¹.mulVec y) (sub_eq_zero.mp hx).symm
    rw [mulVec_mulVec, C.nonsing_inv_mul hC, one_mulVec] at hv
    have hs : s = α - Real.exp s * β := by
      calc
        s = θ ⬝ᵥ C⁻¹.mulVec (a - Real.exp s • b) := congrArg (fun y => θ ⬝ᵥ y) hv
        _ = _ := scalar s
    let w := α - s
    have hw : w = Real.exp s * β := by dsimp [w]; linarith
    have ht : α - w = s := by dsimp [w]; ring
    refine ⟨w, ?_, ht.symm ▸ hv⟩
    calc
      w * Real.exp w = (Real.exp s * β) * Real.exp w := congrArg (fun c => c * Real.exp w) hw
      _ = β * (Real.exp s * Real.exp w) := by ring
      _ = β * Real.exp α := by rw [← Real.exp_add, show s + w = α by dsimp [w]; ring]
  · rintro ⟨w, hw, hx⟩
    have hβ : Real.exp (α - w) * β = w := by
      calc
        _ = (β * Real.exp α) / Real.exp w := by rw [Real.exp_sub]; ring
        _ = _ := (div_eq_iff (Real.exp_pos w).ne').2 hw.symm
    have hs : s = α - w := by
      calc
        s = θ ⬝ᵥ C⁻¹.mulVec (a - Real.exp (α - w) • b) := congrArg (fun y => θ ⬝ᵥ y) hx
        _ = α - w := by rw [scalar, hβ]
    have hv := congrArg (fun y => C.mulVec y) hx
    rw [mulVec_mulVec, C.mul_nonsing_inv hC, one_mulVec] at hv
    rw [hs, hv, sub_self]
