import OMAStatements.S_mo_442830

namespace OMA.X_mo_442830

noncomputable def u (t : ℝ) : ℂ := Complex.exp (-Complex.I * ((t : ℂ) ^ 2))

noncomputable def U (t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => u t

noncomputable def H (r : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => ((2 * r : ℝ) : ℂ)

theorem u_deriv (r : ℝ) : HasDerivAt u (-Complex.I * (((2 * r : ℝ) : ℂ) * u r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => -Complex.I * ((t : ℂ) ^ 2)) (-Complex.I * (2 * (r : ℂ) * 1)) r := by
    have := (h1.pow 2).const_mul (-Complex.I)
    simpa using this
  have h3 := h2.cexp
  unfold u
  convert h3 using 1
  push_cast
  ring

theorem u_norm (t : ℝ) : (starRingEnd ℂ) (u t) * u t = 1 := by
  unfold u
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : (starRingEnd ℂ) (-Complex.I * ((t : ℂ) ^ 2)) + -Complex.I * ((t : ℂ) ^ 2) = 0 := by
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [this, Complex.exp_zero]

theorem u_norm' (t : ℝ) : u t * (starRingEnd ℂ) (u t) = 1 := by
  rw [mul_comm]; exact u_norm t

end OMA.X_mo_442830

open OMA.X_mo_442830 in
theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro h
  have := h 1 Set.univ H U (Set.mem_univ 0) ?_ ?_ ?_ ?_
  · obtain ⟨_, h2⟩ := this
    have e := h2 1 (Set.mem_univ _) 1 (Set.mem_univ _) (Set.mem_univ _)
    have e2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) e
    simp only [U, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at e2
    unfold u at e2
    rw [← Complex.exp_add] at e2
    have e3 : Complex.exp (-Complex.I * 2) = 1 := by
      have hne : Complex.exp (-Complex.I * 2) ≠ 0 := Complex.exp_ne_zero _
      have : Complex.exp (-Complex.I * 4) = Complex.exp (-Complex.I * 2) * Complex.exp (-Complex.I * 2) := by
        rw [← Complex.exp_add]; ring_nf
      have e4 : Complex.exp (-Complex.I * 4) = Complex.exp (-Complex.I * 2) := by
        convert e2 using 2 <;> push_cast <;> ring
      rw [this] at e4
      have := mul_left_cancel₀ hne (e4.trans (mul_one _).symm)
      exact this
    rw [Complex.exp_eq_one_iff] at e3
    obtain ⟨n, hn⟩ := e3
    have hre := congrArg Complex.im hn
    simp at hre
    have hpi := Real.pi_gt_three
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith
    · subst hn0; simp at hre
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith
  · intro r
    ext i j
    fin_cases i; fin_cases j
    simp [H, Matrix.conjTranspose_apply]
  · intro t _
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, u_norm, u_norm']
  · ext i j
    fin_cases i; fin_cases j
    simp [U, u]
  · intro t _ r _ i j
    fin_cases i; fin_cases j
    have := (u_deriv r).hasDerivWithinAt (s := Set.uIcc 0 t)
    simp only [U, H, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    exact this
