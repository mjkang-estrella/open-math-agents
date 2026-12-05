import OMAStatements.S_arxiv_2511_02111
import Mathlib

namespace OMA.X_arxiv_2511_02111

open unitInterval

private def interpolate (x y t : I) : I :=
  ⟨(x : ℝ) * (1 - (t : ℝ)) + (y : ℝ) * (t : ℝ), by
    have ht := sub_nonneg.mpr t.prop.2
    refine ⟨add_nonneg (mul_nonneg x.prop.1 ht) (mul_nonneg y.prop.1 t.prop.1), ?_⟩
    calc
      _ ≤ 1 * (1 - (t : ℝ)) + 1 * (t : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right x.prop.2 ht)
          (mul_le_mul_of_nonneg_right y.prop.2 t.prop.1)
      _ = 1 := by ring⟩

end OMA.X_arxiv_2511_02111

open unitInterval OMA.S_arxiv_2511_02111 OMA.X_arxiv_2511_02111 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02111.main := by
  intro n X _ h
  let p : C((Fin n → I) × I × I × I, (Fin n → I) × I) :=
    ⟨fun v => (v.1, interpolate v.2.1 v.2.2.1 v.2.2.2), by
      apply continuous_fst.prodMk
      unfold interpolate
      apply Continuous.subtype_mk
      fun_prop⟩
  refine ⟨h.comp p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro u a b
    apply congrArg (fun v : I => h (u, v))
    apply Subtype.ext
    simp [interpolate, fold, coe_symm_eq]
    <;> ring
