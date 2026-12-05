import OMAStatements.S_mo_491005

open Matrix
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_491005.main := by
  intro n A B a b c d h δ hh hδ
  let M := Matrix (Fin (n+1)) (Fin (n+1)) ℝ
  let X := (A⁻¹*B)ᵀ
  let u := a*d/h^2
  let v := b*d/h
  let C := 1+c*d
  let E : M := u • X^2+v • X
  let L : M := C • 1-u • X^2-v • X
  have hL : L = C • 1-E := by dsimp [L,E]; abel
  change δ+|u| * ‖X‖^2+|v| * ‖X‖ ≤ |C| → IsUnit L ∧ ‖L⁻¹‖ ≤ 1/δ
  intro hgap
  have hE : ‖E‖ ≤ |u| * ‖X‖^2+|v| * ‖X‖ := by
    change ‖u • X^2+v • X‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (norm_pow_le X 2) (abs_nonneg _)) _
  have hgap' : δ+‖E‖ ≤ |C| := by linarith
  have hC : C ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at hgap'
    linarith [norm_nonneg E]
  have hsmall : ‖C⁻¹ • E‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_eq_div]
    exact (div_lt_iff₀ (abs_pos.mpr hC)).mpr (by linarith)
  have hu : IsUnit L := by
    have he : C • (1-C⁻¹ • E) = L := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hC,one_smul,hL]
    rw [← he,Algebra.smul_def]
    exact (isUnit_iff_ne_zero.mpr hC).map (algebraMap ℝ M) |>.mul (isUnit_one_sub_of_norm_lt_one hsmall)
  refine ⟨hu,?_⟩
  have hmul : L*L⁻¹ = 1 := mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have Eeq : C • L⁻¹ = 1+E*L⁻¹ := by
    have he := hmul
    nth_rw 1 [hL] at he
    rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_iff_eq_add] at he
    exact he
  have hn := calc
    |C| * ‖L⁻¹‖ = ‖C • L⁻¹‖ := (norm_smul C _).symm
    _ = ‖1+E*L⁻¹‖ := by rw [Eeq]
    _ ≤ 1+‖E‖*‖L⁻¹‖ := by
      exact (norm_add_le _ _).trans (by simpa using add_le_add_left (norm_mul_le E L⁻¹) (1:ℝ))
  apply (le_div_iff₀ hδ).mpr
  nlinarith [mul_le_mul_of_nonneg_right hgap' (norm_nonneg L⁻¹)]
