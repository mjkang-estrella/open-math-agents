import OMAStatements.S_mo_358029

namespace OMA.X_mo_358029

open OMA.S_mo_358029 MeasureTheory
open scoped Interval

private noncomputable def period : ℝ := 2*Real.pi

private noncomputable def mode (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((n : ℂ)*Complex.I*(x : ℂ))

private theorem kernel_integrable (t : ℝ) :
    IntervalIntegrable (G t) volume 0 period := by
  have hA : AnalyticOnNhd ℝ (fun s : ℝ => 4*Real.sin ((t-s)/2)^2) [[0,period]] := by
    intro s _
    fun_prop
  have hL : IntervalIntegrable (fun s : ℝ => Real.log (4*Real.sin ((t-s)/2)^2)) volume 0 period :=
    hA.meromorphicOn.intervalIntegrable_log
  exact (hL.sub intervalIntegrable_const).const_mul _

private theorem kernel_periodic : Function.Periodic (G 0) period := by
  intro x
  unfold G period
  rw [show (0-(x+2*Real.pi))/2 = (0-x)/2-Real.pi by ring, Real.sin_sub_pi, neg_sq]

private theorem mode_at_period (n : ℕ) : mode n period = 1 := by
  unfold mode period
  push_cast
  rw [show (n : ℂ)*Complex.I*(2*(Real.pi : ℂ)) =
      (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I]

private theorem mode_periodic (n : ℕ) : Function.Periodic (mode n) period := by
  intro x
  change Complex.exp ((n : ℂ)*Complex.I*((x+period : ℝ) : ℂ)) = _
  push_cast
  rw [mul_add, Complex.exp_add, show Complex.exp ((n : ℂ)*Complex.I*(period : ℂ)) = 1 from
    mode_at_period n, mul_one]
  rfl

private theorem mode_integral (n : ℕ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..period, mode n x) = 0 := by
  have hz : (n : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  unfold mode
  rw [integral_exp_mul_complex hz]
  change (mode n period - Complex.exp ((n : ℂ)*Complex.I*((0 : ℝ) : ℂ))) /
    ((n : ℂ)*Complex.I) = 0
  simp [mode_at_period]

private theorem double_integral (n : ℕ) :
    (∫ t in (0 : ℝ)..period, ∫ s in (0 : ℝ)..period,
      (G t s : ℂ)*(mode n s*mode 1 t)) = 0 := by
  let F (u : ℝ) : ℂ := (G 0 u : ℂ)*mode n u
  have hp : Function.Periodic F period := by
    intro u
    dsimp only [F]
    rw [kernel_periodic u, mode_periodic n u]
  have hinner (t : ℝ) :
      (∫ s in (0 : ℝ)..period, (G t s : ℂ)*(mode n s*mode 1 t)) =
        (∫ u in (0 : ℝ)..period, F u)*mode (n+1) t := by
    calc
      _ = ∫ s in (0 : ℝ)..period, F (s+(-t))*mode (n+1) t := by
        apply intervalIntegral.integral_congr
        intro s _
        have hg : G t s = G 0 (s + (-t)) := by
          unfold G
          rw [show 0-(s + (-t)) = t-s by ring]
        have he : mode n s*mode 1 t = mode n (s + (-t))*mode (n+1) t := by
          unfold mode
          simp only [← Complex.exp_add]
          congr 1
          push_cast
          ring
        change (G t s : ℂ) * (mode n s * mode 1 t) = F (s+(-t))*mode (n+1) t
        rw [hg,he]
        simp only [F, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_add_right]
        congr 1
        simpa only [zero_add, add_zero, add_comm period (-t)] using hp.intervalIntegral_add_eq (-t) 0
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, mode_integral (n+1) (by omega), mul_zero]

theorem result : type_of% @OMA.S_mo_358029.main := by
  refine ⟨kernel_integrable, ?_, ?_⟩
  · simpa [period, mode] using double_integral 1
  · simpa [period, mode] using double_integral 2

end OMA.X_mo_358029

theorem OMA.solution : type_of% @OMA.S_mo_358029.main := OMA.X_mo_358029.result
