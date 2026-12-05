import OMAStatements.S_mo_178013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178013.main) := by
  intro h
  let x0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hx0 : ‖x0‖ = 1 := by simp [x0]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hH : H.conjTranspose = -H := by
    simp [H, Matrix.conjTranspose_smul]
  obtain ⟨γ, hγ, hnorm, hk, hk'⟩ := h 2 1 le_rfl le_rfl H hH x0 hx0
  set v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (H.mulVec x0.ofLp) with hv
  have hv0 : v ≠ 0 := by
    intro hv0
    have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) hv0
    simp [v, H, x0] at this
  have h1 : deriv γ 0 = v := by
    have := hk 1 le_rfl
    rw [iteratedDeriv_one, pow_one] at this
    exact this
  have h2 : deriv (deriv γ) 0 = 0 := by
    have := hk' 2 (by norm_num)
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have hγ' : ContDiff ℝ (⊤ : ℕ∞) γ := hγ.of_le le_top
  have hd1 : Differentiable ℝ γ := (contDiff_infty_iff_deriv.mp hγ').1
  have hd2 : Differentiable ℝ (deriv γ) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hγ').2).1
  let ψ : ℝ → ℂ := fun t => inner ℂ (γ t) (deriv γ t) + inner ℂ (deriv γ t) (γ t)
  have hψ0 : ∀ t, ψ t = 0 := by
    intro t
    have hφ : HasDerivAt (fun s => inner ℂ (γ s) (γ s)) (ψ t) t :=
      (hd1 t).hasDerivAt.inner ℂ (hd1 t).hasDerivAt
    have hc : (fun s => inner ℂ (γ s) (γ s)) = fun _ => (1 : ℂ) := by
      funext s
      rw [inner_self_eq_norm_sq_to_K, hnorm s]
      simp
    rw [hc] at hφ
    exact hφ.unique (hasDerivAt_const t 1)
  have hψ : HasDerivAt ψ
      ((inner ℂ (γ 0) (deriv (deriv γ) 0) + inner ℂ (deriv γ 0) (deriv γ 0)) +
        (inner ℂ (deriv γ 0) (deriv γ 0) + inner ℂ (deriv (deriv γ) 0) (γ 0))) 0 :=
    ((hd1 0).hasDerivAt.inner ℂ (hd2 0).hasDerivAt).add
      ((hd2 0).hasDerivAt.inner ℂ (hd1 0).hasDerivAt)
  have hψc : ψ = fun _ => (0 : ℂ) := funext hψ0
  rw [hψc, h1, h2] at hψ
  have hz := hψ.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  simp only [inner_zero_right, inner_zero_left, zero_add, add_zero] at hz
  have hvv : inner ℂ v v = (0 : ℂ) := by
    have : (2 : ℂ) * inner ℂ v v = 0 := by rw [two_mul]; exact hz
    simpa using this
  exact hv0 (inner_self_eq_zero.mp hvv)
