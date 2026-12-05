import OMAStatements.S_mo_362698
import Mathlib

open OMA.S_mo_362698

namespace OMA.X_mo_362698

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bounded_cases : ∀ (n r : Fin 7), ∀ lam ∈ partitions n.val,
    ((∃ c ∈ comps n.val r.val, (pieri c).count lam ≠ 0) ↔ lam.length ≤ r.val) := by
  decide +kernel

end OMA.X_mo_362698

open OMA.X_mo_362698 in
theorem OMA.solution : type_of% @OMA.S_mo_362698.main := by
  intro n hn r hr lam hlam
  exact bounded_cases ⟨n, by omega⟩ ⟨r, by omega⟩ lam hlam
