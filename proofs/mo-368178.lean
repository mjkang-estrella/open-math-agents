import OMAStatements.S_mo_368178

namespace OMA.X_mo_368178

def edges : Finset (Fin 5 × Fin 5) := {(0,1),(0,2),(1,3),(2,4)}
def G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j => (i,j) ∈ edges
instance : DecidableRel G.Adj := fun i j => by unfold G; rw [SimpleGraph.fromRel_adj]; infer_instance
def other : Equiv.Perm (Fin 5) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

end OMA.X_mo_368178

open OMA.S_mo_368178 OMA.X_mo_368178 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro H
  have hg : greedy G (Equiv.refl _) := by unfold greedy; decide
  have better : majorizes (fun i => remainingDegree G other i i)
      (fun i => remainingDegree G (Equiv.refl _) i i) := by unfold majorizes; decide
  have bad := H 5 G (Equiv.refl _) hg other better
  have impossible : ¬ majorizes (fun i => remainingDegree G (Equiv.refl _) i i)
      (fun i => remainingDegree G other i i) := by unfold majorizes; decide
  exact impossible bad
