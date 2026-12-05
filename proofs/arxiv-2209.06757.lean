import OMAStatements.S_arxiv_2209_06757

open Matrix OMA.S_arxiv_2209_06757
open scoped Matrix Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  rintro n A₀ Aτ τ _ root ⟨v, hv, he⟩
  let e := (EuclideanSpace.equiv (Fin n) ℂ).symm
  have hv' : e v ≠ 0 := by
    intro hz
    apply hv
    exact e.injective (by simpa using hz)
  have hpos : 0 < ‖e v‖ := norm_pos_iff.mpr hv'
  have hb := (characteristicMatrix A₀ Aτ τ root).l2_opNorm_mulVec (e v)
  change ‖e (characteristicMatrix A₀ Aτ τ root *ᵥ v)‖ ≤
    ‖characteristicMatrix A₀ Aτ τ root‖ * ‖e v‖ at hb
  rw [he, map_smul, norm_smul] at hb
  exact le_of_mul_le_mul_right hb hpos
