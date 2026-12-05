import OMAStatements.S_mo_105044

open OMA.S_mo_105044 MeasureTheory
open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_105044.main := by
  intro E _ _ _ M _ _ _ n ω X hω x
  let a : E := X x
  have hp : IntervalIntegrable (fun t => timePart (ω x t)) volume 0 1 :=
    (timePart.continuous.comp (hω x)).intervalIntegrable _ _
  unfold homotopy
  rw [← (contract a).intervalIntegral_comp_comm hp, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  apply ContinuousAlternatingMap.ext
  intro z
  let ev : Fin n → E × ℝ := fun i => (z i, 0)
  let v : Fin (n + 2) → E × ℝ := Matrix.vecCons (0, 1) (Matrix.vecCons (a, 0) ev)
  let w : Fin (n + 2) → E × ℝ := Matrix.vecCons (a, 0) (Matrix.vecCons (0, 1) ev)
  simp only [ContinuousAlternatingMap.neg_apply]
  have hemb : (fun i => ((Matrix.vecCons a z) i, (0 : ℝ))) =
      Matrix.vecCons (a, 0) ev := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [ev]
  change (ω x t) (Matrix.vecCons (0, 1) (fun i => ((Matrix.vecCons a z) i, 0))) =
    -(ω x t) w
  rw [hemb]
  change (ω x t).toAlternatingMap v = -(ω x t).toAlternatingMap w
  have he : w ∘ Equiv.swap 0 1 = v := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [v, w]
    · change w (Equiv.swap 0 1 1) = v 1
      simp [v, w]
    · change w (Equiv.swap 0 1 k.succ.succ) = v k.succ.succ
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (show k.succ.succ ≠ (1 : Fin (n + 2)) from by
          intro h
          have hh : k.succ = 0 := Fin.succ_inj.mp h
          exact Fin.succ_ne_zero _ hh)]
      rfl
  rw [← he, (ω x t).toAlternatingMap.map_swap w (Fin.zero_ne_one' (n := n + 1))]
