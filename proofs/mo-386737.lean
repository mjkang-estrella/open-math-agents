import OMAStatements.S_mo_386737
import Mathlib

open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα hInt
  let g := fun x : ℝ => (x + 1)^ν * (2*x + 1)^k * Real.exp (-p*x)
  have hg₁ : ContinuousAt (fun x : ℝ => (x+1)^ν) 0 :=
    (continuous_id.add continuous_const).continuousAt.zpow₀ _ (by norm_num)
  have hg₂ : ContinuousAt (fun x : ℝ => (2*x+1)^k) 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.zpow₀ _ (by norm_num)
  have hg : ContinuousAt g 0 :=
    (hg₁.mul hg₂).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  have hg0 : g 0 = 1 := by simp [g]
  have hev : ∀ᶠ x in nhds (0 : ℝ), 1/2 < g x :=
    hg.eventually (Ioi_mem_nhds (by rw [hg0]; norm_num))
  obtain ⟨d,hd,hgpos⟩ := Metric.eventually_nhds_iff.mp hev
  have hi : IntegrableOn (fun x : ℝ => g x * x^α) (Ioo 0 d) := by
    apply (hInt.mono_set fun _ hx => hx.1).congr_fun _ measurableSet_Ioo
    intro x hx
    unfold g
    ring
  have hdom : IntegrableOn (fun x : ℝ => x ^ (α : ℝ)) (Ioo 0 d) := by
    refine (hi.const_mul (2:ℝ)).mono (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxd : dist x 0 < d := by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2
    have hxg := hgpos hxd
    have hxz : 0 ≤ x^α := zpow_nonneg hx.1.le _
    rw [Real.rpow_intCast, Real.norm_of_nonneg hxz,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hxz))]
    nlinarith [mul_nonneg hxz (show 0 ≤ 2*g x - 1 by linarith)]
  have hlt : (-1 : ℝ) < (α : ℝ) := (intervalIntegral.integrableOn_Ioo_rpow_iff hd).mp hdom
  exact (not_lt_of_ge hα) (by exact_mod_cast hlt)
