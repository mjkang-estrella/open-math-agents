import OMAStatements.S_mo_471711

open OMA.S_mo_471711 in
theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ hD hE
  intro u v w
  have hu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    show (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁)) = _
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hvdef : v = -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)) := rfl
  have hw : w = 1 := rfl
  clear_value u v w
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = -(y₁⁻¹ * (x₁ * u + z₁)) := ⟨_, rfl⟩
  have eq1 : x₁ * u + y₁ * v' + z₁ = 0 := by
    rw [hv', mul_neg, ← mul_assoc, mul_inv_cancel₀ hy₁, one_mul]
    abel
  have eq2 : x₂ * u + y₂ * v' + z₂ = 0 := by
    have h : y₂⁻¹ * (x₂ * u + y₂ * v' + z₂) = 0 := by
      calc y₂⁻¹ * (x₂ * u + y₂ * v' + z₂) = y₂⁻¹ * x₂ * u + v' + y₂⁻¹ * z₂ := by
            rw [mul_add, mul_add, ← mul_assoc y₂⁻¹ y₂, inv_mul_cancel₀ hy₂, one_mul, ← mul_assoc]
        _ = (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u + (y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
            rw [hv']
            noncomm_ring
        _ = 0 := by rw [hu]; abel
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hy₂)
  have g1 : u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁ = 0 := by
    have := congrArg (x₁⁻¹ * ·) eq1
    simp only [mul_zero] at this
    rw [← this, mul_add, mul_add, ← mul_assoc x₁⁻¹ x₁, inv_mul_cancel₀ hx₁, one_mul, ← mul_assoc]
  have g2 : u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂ = 0 := by
    have := congrArg (x₂⁻¹ * ·) eq2
    simp only [mul_zero] at this
    rw [← this, mul_add, mul_add, ← mul_assoc x₂⁻¹ x₂, inv_mul_cancel₀ hx₂, one_mul, ← mul_assoc]
  have a1 : x₁⁻¹ * y₁ * v' = -u - x₁⁻¹ * z₁ := by
    rw [← sub_eq_zero, ← g1]
    abel
  have a2 : x₂⁻¹ * y₂ * v' = -u - x₂⁻¹ * z₂ := by
    rw [← sub_eq_zero, ← g2]
    abel
  have hEv : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v' = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    rw [sub_mul, a1, a2]
    abel
  have hvv : v' = v := by
    rw [hvdef, ← mul_neg, ← hEv, ← mul_assoc, inv_mul_cancel₀ hE, one_mul]
  rw [← hvv]
  rw [hw, mul_one, mul_one]
  exact ⟨eq1, eq2⟩
