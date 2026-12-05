import OMAStatements.S_mo_309299

namespace OMA.X_mo_309299

open OMA.S_mo_309299
open scoped ENNReal

lemma joinCost {V : Type*} (w : V → V → ℝ≥0∞) (x y z : V) (p q : List V) :
    walkCost w x z (p ++ y :: q) = walkCost w x y p + walkCost w y z q := by
  induction p generalizing x with
  | nil => rfl
  | cons u p ih => simp only [List.cons_append, walkCost, ih, add_assoc]

lemma triangle {V : Type*} (w : V → V → ℝ≥0∞) (x y z : V) :
    shortest w x z ≤ shortest w x y + shortest w y z := by
  unfold shortest
  rw [ENNReal.iInf_add]
  simp_rw [ENNReal.add_iInf]
  refine le_iInf fun p => le_iInf fun q => ?_
  rw [← joinCost]
  exact iInf_le _ _

end OMA.X_mo_309299

open OMA.S_mo_309299 OMA.X_mo_309299 in
theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  intro V _ w S _ _ hconnected x y
  refine ⟨?_, le_antisymm (iInf_le _ []) ?_⟩
  · obtain ⟨p, hp⟩ := hconnected x y
    exact (iInf_le _ p).trans_lt hp
  · apply le_iInf
    intro p
    induction p generalizing x with
    | nil => rfl
    | cons z p ih =>
      exact (triangle w x z y).trans (add_le_add le_rfl (ih z))
