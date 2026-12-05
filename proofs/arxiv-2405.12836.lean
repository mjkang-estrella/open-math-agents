import OMAStatements.S_arxiv_2405_12836

open OMA.S_arxiv_2405_12836

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12836.main := by
  intro n d _ p v D _ c h
  classical
  have hs : ∑ i : Fin n, (conflictGraph p v D).degree i ≤ n * c := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  omega
