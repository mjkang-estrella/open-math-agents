import OMAStatements.S_mo_322136
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_322136.main := by
  intro n hn
  let f : AddCircle (1 : ℝ) → ℂ := fun x => AddCircle.toCircle x
  have hf : Measurable f := (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
  have hp := Measure.measurePreserving_zsmul (volume : Measure (AddCircle (1 : ℝ))) hn
  have heq : (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x ^ n : Circle) : ℂ)) =
      f ∘ fun x => n • x := by
    funext x
    simp only [Function.comp_apply, f, AddCircle.toCircle_zsmul]
  rw [heq, ← Measure.map_map hf hp.measurable, hp.map_eq]
