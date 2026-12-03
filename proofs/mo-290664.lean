import OMAStatements.S_mo_290664
import Mathlib

open MeasureTheory ProbabilityTheory Set OMA.S_mo_290664

theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t C row
  let Z (ω : Ω) (e : Edges n) : ℝ := X e ω
  have hZ : Measurable Z := measurable_pi_lambda _ hX
  have hC : C = univ.pi (fun _ : Edges n => Icc (0 : ℝ) 1) := by
    ext z
    change (∀ e, z e ∈ Icc (0 : ℝ) 1) ↔ z ∈ univ.pi _
    simp only [Set.mem_pi,Set.mem_univ,true_implies]
  have hmap : P.map Z = (volume : Measure (Edges n → ℝ)).restrict C := by
    rw [show P.map Z = Measure.pi (fun e => P.map (X e)) from
      hInd.map_fun_eq_pi_map (fun e => (hX e).aemeasurable)]
    simp_rw [hUniform]
    rw [hC,volume_pi,Measure.restrict_pi_pi]
  have hrow (i : Fin n) : Measurable (fun z => row z i) := by
    apply measurable_const.add
    apply Finset.measurable_sum
    intro j _
    unfold OMA.S_mo_290664.offDiag
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
    · exact measurable_const
  let U : Set (Edges n → ℝ) := {z | ∀ i, row z i ≤ t}
  let D : Set (Edges n → ℝ) := {z | ∀ i, t ≤ row z i}
  have hU : MeasurableSet U := by
    rw [show U = ⋂ i : Fin n, {z | row z i ≤ t} by ext z; simp [U]]
    exact MeasurableSet.iInter fun i => measurableSet_le (hrow i) measurable_const
  have hD : MeasurableSet D := by
    rw [show D = ⋂ i : Fin n, {z | t ≤ row z i} by ext z; simp [D]]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hrow i)
  have h (S : Set (Edges n → ℝ)) (hS : MeasurableSet S) :
      P (Z ⁻¹' S) = volume (S ∩ C) := by
    rw [← Measure.map_apply hZ hS,hmap,Measure.restrict_apply hS]
  exact ⟨h U hU,h D hD⟩
