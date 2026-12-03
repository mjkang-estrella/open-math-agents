import OMAStatements.S_mo_78862

namespace OMA.X_mo_78862

open OMA.S_mo_78862 Set MeasureTheory

theorem period_formula {n : ℕ} {a : Coeff n} {q : ℝ → ℂ}
    (hq : ContDiff ℝ 1 q) (hn : ∀ t, q t ≠ 0) (v w : ℂ × Jet n) :
    LiftTransport a q v w ↔ ∃ u, Parallel a q u ∧ u 0 = v.2 ∧ u 1 = w.2 ∧
      w.1 - v.1 = ∫ t in (0:ℝ)..1, speed q t * u t 0 := by
  have hc {u : ℝ → Jet n} (hu : Parallel a q u) :
      Continuous (fun t => speed q t * u t 0) := by
    exact ((hq.continuous_deriv (by norm_num)).div hq.continuous hn).mul
      (continuous_iff_continuousAt.mpr fun t => (hu t 0).continuousAt)
  constructor
  · rintro ⟨u,h,hu,hh,rfl,rfl⟩
    exact ⟨u,hu,rfl,rfl,(intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hh t) ((hc hu).intervalIntegrable _ _)).symm⟩
  · rintro ⟨u,hu,h₀,h₁,hw⟩
    refine ⟨u, fun t => v.1 + ∫ s in (0:ℝ)..t, speed q s * u s 0, hu, ?_, ?_, ?_⟩
    · intro t
      exact (intervalIntegral.integral_hasDerivAt_right ((hc hu).intervalIntegrable _ _)
        ((hc hu).stronglyMeasurable.stronglyMeasurableAtFilter) (hc hu).continuousAt).const_add _
    · simp [h₀]
    · dsimp only; rw [← hw, h₁]; simp

private def coeff (k : ℂ) : Coeff 0 := fun _ _ => k
private def U : Set ℂ := {0}ᶜ

private theorem regular (k : ℂ) : Regular univ U (coeff k) := by
  refine ⟨isOpen_univ, isClosed_singleton.isOpen_compl, subset_univ _, by simp [U],
    fun _ _ _ => analyticAt_const, ?_⟩
  intro b hb i
  have e : b = 0 := by simpa [U] using hb.2
  subst b
  exact ⟨fun _ => k, analyticAt_const, by simp [coeff]⟩

private theorem scalar {q : ℝ → ℂ} {u : ℝ → Jet 0} {k : ℂ} :
    Parallel (coeff k) q u ↔ ∀ t, HasDerivAt (fun s => u s 0)
      (speed q t * (k * u t 0)) t := by
  constructor
  · intro h t
    simpa [entry,coeff,Fin.sum_univ_one] using h t 0
  · intro h t i
    have ei : i = 0 := Fin.eq_zero _
    subst i
    simpa [entry,coeff,Fin.sum_univ_one] using h t

private theorem flat {f : ℝ → ℂ} (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

private theorem nonzero {q : ℝ → ℂ} (hq : Based U 1 q) (t : ℝ) : q t ≠ 0 := hq.2.1 t

private theorem closes {q : ℝ → ℂ} (hq : Based U 1 q)
    {u : ℝ → Jet 0} (hu : Parallel (coeff 1) q u) : u 0 = u 1 := by
  have hc (t : ℝ) : HasDerivAt (fun s => u s 0 / q s) 0 t := by
    have h := ((scalar.mp hu t).div ((hq.1.differentiable (by norm_num) t).hasDerivAt)
      (nonzero hq t))
    apply h.congr_deriv
    unfold speed
    field_simp [nonzero hq t]
    ring
  have he := flat hc 0 1
  funext i
  have ei : i = 0 := Fin.eq_zero _
  simpa [ei,hq.2.2.1,hq.2.2.2] using he

private theorem same : SameMonodromy U 1 (Transport (coeff 0)) (Transport (coeff 1)) := by
  refine ⟨LinearEquiv.refl _ _, ?_⟩
  intro q hq v w
  change Transport _ _ v w ↔ Transport _ _ v w
  have zeroClosed {u : ℝ → Jet 0} (h : Parallel (coeff 0) q u) : u 0 = u 1 := by
    have he := flat (f := fun t => u t 0) (fun t => by simpa using scalar.mp h t) 0 1
    funext i
    simpa [Fin.eq_zero i] using he
  constructor
  · rintro ⟨u,hu,rfl,rfl⟩
    refine ⟨fun t i => q t * u 0 i, scalar.mpr ?_, ?_, ?_⟩
    · intro t
      have hh := ((hq.1.differentiable (by norm_num) t).hasDerivAt).mul_const (u 0 0)
      apply hh.congr_deriv
      unfold speed
      field_simp [nonzero hq t]
    · simp [hq.2.2.1]
    · simp [hq.2.2.2,zeroClosed hu]
  · rintro ⟨u,hu,rfl,rfl⟩
    exact ⟨fun _ => u 0, scalar.mpr (fun t => by simpa using hasDerivAt_const t (u 0 0)),
      rfl,closes hq hu⟩

private theorem liftClosed {q : ℝ → ℂ} (hq : Based U 1 q) {v w : ℂ × Jet 0}
    (h : LiftTransport (coeff 1) q v w) : v = w := by
  obtain ⟨u,h,hu,hh,rfl,rfl⟩ := h
  have he := closes hq hu
  have hf : h 0 - u 0 0 = h 1 - u 1 0 := flat (f := fun t => h t - u t 0) (fun t => by
    simpa using! (hh t).sub (scalar.mp hu t)) 0 1
  rw [he] at hf
  exact Prod.ext (sub_left_inj.mp hf) he

private noncomputable def turn : ℂ := 2 * Real.pi * Complex.I
private noncomputable def loopPath (t : ℝ) := Complex.exp (turn * (t:ℂ))

private theorem loopBased : Based U 1 loopPath := by
  refine ⟨(contDiff_const.mul Complex.ofRealCLM.contDiff).cexp, fun t => Complex.exp_ne_zero _, ?_, ?_⟩
  · simp [loopPath]
  · simp [loopPath,turn,Complex.exp_two_pi_mul_I]

private theorem loopSpeed (t : ℝ) : speed loopPath t = turn := by
  have hh : HasDerivAt loopPath (loopPath t * turn) t := by
    unfold loopPath
    simpa [Complex.ofRealCLM_apply] using! ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul turn).cexp
  rw [speed, hh.deriv]
  field_simp [nonzero loopBased t]

private theorem twist : LiftTransport (coeff 0) loopPath (0,1) (turn,1) := by
  apply (period_formula loopBased.1 (nonzero loopBased) _ _).mpr
  refine ⟨fun _ _ => 1, scalar.mpr (fun t => by simpa using hasDerivAt_const t (1:ℂ)), rfl,rfl, ?_⟩
  simp [loopSpeed]

end OMA.X_mo_78862

open OMA.S_mo_78862 OMA.X_mo_78862 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78862.main) := by
  intro h
  obtain ⟨e,he⟩ := h 0 Set.univ U 1 (coeff 0) (coeff 1) (by simp [U]) (regular _) (regular _) same
  have hh := e.injective (liftClosed loopBased ((he _ loopBased _ _).mp twist))
  have hz : (0:ℂ) = turn := congrArg Prod.fst hh
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero) hz.symm

