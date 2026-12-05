import OMAStatements.S_arxiv_2108_00226

open OMA.S_arxiv_2108_00226 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226.main := by
  classical
  intro R _ m n p v
  let e := ((univ : Finset (Fin m)).val.map p).esymm
  have expand (i : Fin n) : ∏ j, (1+p j*v i) = ∑ k : Fin (m+1), e k * v i^(k:ℕ) := by
    rw [prod_one_add, sum_powerset, Fin.sum_univ_eq_sum_range (fun k => e k * v i^k) (m+1)]
    simp only [card_univ,Fintype.card_fin]
    apply sum_congr rfl
    intro k _
    change _ = ((univ.val.map p).esymm (k:ℕ)) * _
    rw [esymm_map_val,sum_mul]
    exact sum_congr rfl (fun s hs => by simp [prod_mul_distrib, (mem_powersetCard.mp hs).2])
  simp_rw [expand]
  rw [Fintype.prod_sum]
  let K := Fin n → Fin (m+1)
  have part (k : K) : elementaryProduct p (parts k) = ∏ i, e (k i) := by
    unfold elementaryProduct parts
    rw [Multiset.map_map,Finset.prod_map_val]
    rfl
  calc
    _ = ∑ μ ∈ (univ : Finset K).image parts, ∑ k ∈ univ.filter (fun k : K => parts k = μ),
          ∏ i, (e (k i) * v i^(k i : ℕ)) := by
      apply sum_congr rfl
      intro μ _
      rw [monomialSymmetric,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [← (mem_filter.mp hk).2,part,prod_mul_distrib]
    _ = _ := sum_fiberwise_of_maps_to (fun k hk => mem_image_of_mem parts hk) _
