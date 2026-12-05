import OMAStatements.S_arxiv_2107_00311

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00311.main := by
  intro M _ _ r hr
  let sep (S : Set M) := S.Pairwise (fun x y => r ≤ dist x y)
  obtain ⟨S, hS⟩ := zorn_subset {S : Set M | sep S} (by
    intro c hc chain
    exact ⟨⋃₀ c, chain.pairwise_sUnion.mpr (fun t ht => hc ht),
      fun t ht => subset_sUnion_of_mem ht⟩)
  have separated : sep S := hS.1
  have disj : S.PairwiseDisjoint (fun x => ball x (r / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [separated hx hy hxy]
  refine ⟨S, hS, disj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun i _ => ⟨i, mem_ball_self (by positivity)⟩), ?_, disj⟩
  apply eq_univ_of_forall
  intro x
  simp only [mem_iUnion, mem_ball]
  by_contra! far
  have insertSep : sep (insert x S) := by
    refine pairwise_insert.mpr ⟨separated, ?_⟩
    intro y hy _
    exact ⟨far y hy, dist_comm x y ▸ far y hy⟩
  have hx : x ∈ S := hS.2 insertSep (subset_insert x S) (mem_insert x S)
  simpa using (hr.not_ge (by simpa using far x hx))
