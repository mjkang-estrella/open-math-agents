import OMAStatements.S_mo_251943

open MeasureTheory Set OMA.S_mo_251943 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251943.main) := by
  intro H
  obtain ⟨a,b,ha,hb,pa,pb,he⟩ := H (fun _ => 1) contDiff_const ⟨by simp,by simp⟩
  let A (p : ℝ × ℝ) := fderiv ℝ a p (0,1)
  let B (p : ℝ × ℝ) := fderiv ℝ b p (1,0)
  have cA : Continuous A := (ha.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have cB : Continuous B := (hb.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have ia (x : ℝ) : (∫ y in (0:ℝ)..1, A (x,y)) = 0 := by
    have d (y : ℝ) : HasDerivAt (fun t => a (x,t)) (A (x,y)) y :=
      ((ha.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
      ((cA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simpa using sub_eq_zero.mpr (pa.2 x 0)
  have ib (y : ℝ) : (∫ x in (0:ℝ)..1, B (x,y)) = 0 := by
    have d (x : ℝ) : HasDerivAt (fun t => b (t,y)) (B (x,y)) x :=
      ((hb.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      ((cB.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simpa using sub_eq_zero.mpr (pb.1 0 y)
  have hb1 (x : ℝ) : (∫ y in (0:ℝ)..1, B (x,y)) = 1 := by
    have hxy (y : ℝ) : B (x,y) = A (x,y)+1 := by dsimp [A,B]; linarith [he (x,y)]
    simp_rw [hxy]
    rw [intervalIntegral.integral_add (f := fun y => A (x,y)) (g := fun _ => (1:ℝ)) ((cA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      intervalIntegrable_const,ia]
    norm_num
  have hi : IntegrableOn B (uIoc (0:ℝ) 1 ×ˢ uIoc (0:ℝ) 1) :=
    (cB.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (by rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]; exact Ioc_subset_Icc_self)
        (by rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]; exact Ioc_subset_Icc_self))
  have eq := intervalIntegral_intervalIntegral_swap (F := fun x y => B (x,y)) hi
  simp_rw [hb1,ib] at eq
  norm_num at eq
