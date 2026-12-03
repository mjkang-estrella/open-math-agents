import OMAStatements.S_mo_186728

open MeasureTheory OMA.S_mo_186728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  classical
  intro H
  let μ := (PMF.uniformOfFintype (Fin 2)).toMeasure
  let g (i : Fin 2) : ℝ := i.val
  let f (x : Fin 1 → Fin 2) := g (x 0)
  have hm : Measurable g := measurable_of_finite g
  have hπ := measurePreserving_eval (fun _ : Fin 1 => μ) (0 : Fin 1)
  have hf : StronglyMeasurable f := (hm.comp hπ.measurable).stronglyMeasurable
  have hmean : ∫ x, f x ∂Measure.pi (fun _ : Fin 1 => μ) = 1 / 2 := by
    change (∫ x : Fin 1 → Fin 2, g (Function.eval (β := fun _ : Fin 1 => Fin 2) 0 x) ∂Measure.pi (fun _ : Fin 1 => μ)) = _
    rw [← integral_map hπ.measurable.aemeasurable, hπ.map_eq]
    · norm_num [μ, PMF.integral_eq_sum, PMF.uniformOfFintype_apply, Fin.sum_univ_two, g,
        ENNReal.toReal_inv]
    · exact hm.aestronglyMeasurable
  have hb (x : Fin 1 → Fin 2) (i : Fin 1) (y : Fin 2) :
      ‖f x - f (Function.update x i y)‖ ≤ 1 := by
    fin_cases i
    simp [f, g, Real.norm_eq_abs, abs_le]
    have hx := (x 0).isLt
    have hy := y.isLt
    constructor <;> norm_cast <;> omega
  have he := H 1 (Fin 2) (fun _ => μ) (fun _ => inferInstance) ℝ f (fun _ => 1)
    hf hb (1/4) (by norm_num)
  rw [hmean] at he
  have hu : {x : Fin 1 → Fin 2 | (1/4 : ℝ) < ‖f x - 1/2‖} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    change (1/4 : ℝ) < |((x 0).val : ℝ) - 1/2|
    have hx := (x 0).isLt
    interval_cases (x 0).val <;> norm_num
  rw [hu, measure_univ] at he
  have hlt : ENNReal.ofReal (Real.exp (-2 * (1/4 : ℝ)^2 / ∑ _ : Fin 1, (1:ℝ)^2)) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num), Real.exp_lt_one_iff]
    norm_num
  exact (not_lt_of_ge he) hlt
