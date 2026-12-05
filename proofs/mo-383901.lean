import OMAStatements.S_mo_383901

open Set Filter OMA.S_mo_383901
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_383901.main := by
  let φ : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
    { toFun := fun q => (q.1 * Real.exp q.2, q.2)
      invFun := fun q => (q.1 * Real.exp (-q.2), q.2)
      left_inv := fun q => by
        apply Prod.ext
        · dsimp
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        · rfl
      right_inv := fun q => by
        apply Prod.ext
        · dsimp
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        · rfl }
  refine ⟨φ, ?_, ?_, 0, by simp [φ], ?_⟩
  · change ContDiff ℝ _ (fun q : ℝ × ℝ => (q.1 * Real.exp q.2, q.2))
    exact (contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd)).prodMk contDiff_snd
  · change ContDiff ℝ _ (fun q : ℝ × ℝ => (q.1 * Real.exp (-q.2), q.2))
    exact (contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd.neg)).prodMk contDiff_snd
  intro c
  rintro ⟨U, hU, h0, F, hf, hs, hzero⟩
  let D := fderiv ℝ F (0 : ℝ × ℝ)
  have hD : HasFDerivAt F D 0 :=
    ((hf.differentiableOn (by decide) 0 h0).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  let l := ContinuousLinearMap.inl ℝ ℝ ℝ
  let r := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hline (j : ℝ →L[ℝ] ℝ × ℝ) (hj : ∀ t, φ (j t) = j t) : D.comp j = 0 := by
    have hlocal : (fun _ : ℝ => (0 : Fin c → ℝ)) =ᶠ[𝓝 0] F ∘ j := by
      have hc : ∀ᶠ t in 𝓝 (0 : ℝ), j t ∈ U := j.continuous.continuousAt.eventually
        (hU.eventually_mem (by simpa using h0 : j 0 ∈ U))
      filter_upwards [hc] with t ht
      have hx : j t ∈ {q | φ q = q} ∩ U := ⟨hj t, ht⟩
      rw [hzero] at hx
      exact hx.2.symm
    have hcomp := (show HasFDerivAt F D (j 0) by simpa using hD).comp 0 j.hasFDerivAt
    have hconst : HasFDerivAt (F ∘ j) 0 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (c := (0 : Fin c → ℝ)) (x := (0 : ℝ))).congr_of_eventuallyEq hlocal.symm
    exact hcomp.fderiv.symm.trans hconst.fderiv
  have hl : D.comp l = 0 := hline l fun t => by simp [l, φ]
  have hr : D.comp r = 0 := hline r fun t => by simp [r, φ]
  have hDz : D = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    have heq : q = l q.1 + r q.2 := by ext <;> simp [l, r]
    have hleft : D (l q.1) = 0 := by
      simpa using congrArg (fun f : ℝ →L[ℝ] (Fin c → ℝ) => f q.1) hl
    have hright : D (r q.2) = 0 := by
      simpa using congrArg (fun f : ℝ →L[ℝ] (Fin c → ℝ) => f q.2) hr
    calc
      D q = D (l q.1 + r q.2) := congrArg D heq
      _ = (0 : ℝ × ℝ →L[ℝ] (Fin c → ℝ)) q := by simp [map_add, hleft, hright]
  cases c with
  | zero =>
    let d : ℝ → ℝ × ℝ := fun t => (t, t)
    have hd : Continuous d := continuous_id.prodMk continuous_id
    have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), d t ∈ U := hd.continuousAt.eventually
      (hU.eventually_mem (show d 0 ∈ U from h0))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hpre
    let t := ε / 2
    have ht : 0 < t := by dsimp [t]; linarith
    have htu : d t ∈ U := hball t (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith)
    have htz : F (d t) = 0 := Subsingleton.elim _ _
    have hmem : d t ∈ {q ∈ U | F q = 0} := ⟨htu, htz⟩
    rw [← hzero] at hmem
    have hfix : φ (d t) = d t := hmem.1
    have hfirst : t * Real.exp t = t := congrArg Prod.fst hfix
    have hn : Real.exp t = 1 := mul_left_cancel₀ ht.ne' (hfirst.trans (mul_one t).symm)
    exact ht.ne' ((Real.exp_eq_one_iff _).mp hn)
  | succ c =>
    obtain ⟨q, hq⟩ := hs (fun _ => 1)
    change D q = _ at hq
    rw [hDz] at hq
    have hh := congrFun hq (0 : Fin (c + 1))
    simp at hh
