import OMAStatements.S_arxiv_2602_11999

open MeasureTheory Finset OMA.S_arxiv_2602_11999

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k hsym hint
  let T (i j : I) := differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)
  have hswap (i j : I) (u : Measure (X i)) (v : Measure (X j))
      [SFinite u] [SFinite v] :
      (∫ z, k i j z ∂u.prod v) = -(∫ z, k j i z ∂v.prod u) := by
    calc
      _ = ∫ z, k i j z.swap ∂v.prod u := (integral_prod_swap (μ := u) (ν := v) (k i j)).symm
      _ = ∫ z, -k j i z ∂v.prod u := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by simpa only [Prod.swap_swap] using hsym i j z.swap)
      _ = _ := integral_neg _
  have hT (i j : I) : T i j = -T j i := by
    dsimp [T,differencePairing]
    rw [hswap i j (μ i) (μ j),hswap i j (μ i) (μ' j),hswap i j (μ' i) (μ j),
      hswap i j (μ' i) (μ' j)]
    ring
  change (∑ i, ∑ j, T i j) = 0
  have h : (∑ i, ∑ j, T i j) = -(∑ i, ∑ j, T i j) := by
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => hT j i)
  linarith
