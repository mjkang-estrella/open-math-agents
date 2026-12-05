import OMAStatements.S_mo_484099

open MeasureTheory ProbabilityTheory OMA.S_mo_484099

theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  haveI : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance
  have hgauss : Integrable (fun a : ℝ => a) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hpres (i : Fin n) : MeasurePreserving (fun z : Fin n → ℝ => z i)
      (gauss n) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have hz : Integrable (fun z : Fin n → ℝ => z) (gauss n) :=
    Integrable.of_eval fun i => (hpres i).integrable_comp_of_integrable hgauss
  have hz₀ : (∫ z : Fin n → ℝ, z ∂(gauss n)) = 0 := by
    funext i
    rw [eval_integral (f := fun z : Fin n → ℝ => z) hz.eval]
    change (∫ z : Fin n → ℝ, z i ∂Measure.pi (fun _ => gaussianReal 0 1)) = 0
    rw [integral_eval]
    exact integral_id_gaussianReal
  have hshift : Integrable (fun z : Fin n → ℝ => x + z) (gauss n) :=
    (integrable_const x).add hz
  have hmean : (∫ z : Fin n → ℝ, x + z ∂(gauss n)) = x := by
    rw [integral_add (integrable_const x) hz, hz₀, add_zero]
    simp
  have hlow : ‖x‖ ≤ ∫ z : Fin n → ℝ, ‖x + z‖ ∂(gauss n) := by
    have hm := norm_integral_le_integral_norm (μ := gauss n) (fun z => x + z)
    rwa [hmean] at hm
  have hup : (∫ z : Fin n → ℝ, ‖x + z‖ ∂(gauss n)) ≤ ‖x‖ +
      ∫ z : Fin n → ℝ, ‖z‖ ∂(gauss n) := by
    have hm := integral_mono hshift.norm ((integrable_const ‖x‖).add hz.norm)
      (fun z => norm_add_le x z)
    change (∫ z : Fin n → ℝ, ‖x + z‖ ∂(gauss n)) ≤
      (∫ z : Fin n → ℝ, ‖x‖ + ‖z‖ ∂(gauss n)) at hm
    rwa [integral_add (integrable_const ‖x‖) hz.norm, integral_const, probReal_univ, one_smul] at hm
  unfold F
  rw [integral_sub hshift.norm hz.norm]
  constructor <;> linarith
