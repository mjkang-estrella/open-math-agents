import OMAStatements.S_arxiv_2610_11760

open Finset OMA.S_arxiv_2610_11760

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := by
  classical
  intro m hm A B MA MB δ hA hB ha hb hd
  let U : Finset (Fin m) := univ
  let P (S : Finset (Fin m)) : ℝ := (∏ i ∈ S, δ*B i) * ∏ i ∈ Sᶜ, A i
  let G (k : ℕ) : ℝ := ∑ S ∈ U.powersetCard k, P S
  constructor
  · have hp : (∏ i, (A i+δ*B i)) = ∑ S ∈ U.powerset, P S := by
      simp_rw [add_comm (A _) (δ*B _)]
      simpa only [P,U,compl_eq_univ_sdiff] using Finset.prod_add (fun i => δ*B i) A U
    have hg : (∑ S ∈ U.powerset, P S) = ∑ k ∈ Icc 0 m, G k := by
      rw [powerset_card_biUnion,sum_biUnion]
      · simp only [U,card_univ,Fintype.card_fin,Nat.range_succ_eq_Icc_zero,G]
      · intro i _ j _ hij
        exact U.pairwise_disjoint_powersetCard hij
    have hg₀ : G 0 = ∏ i, A i := by simp [G,P,powersetCard_zero]
    have hg₁ : G 1 = δ * ∑ i, B i * ∏ j ∈ U.erase i, A j := by
      simp only [G,powersetCard_one,sum_map,Function.Embedding.coeFn_mk,P,prod_singleton,
        compl_eq_univ_sdiff,sdiff_singleton_eq_erase,U,mul_assoc,mul_sum]
    have hsplit : Icc 0 m = insert 0 (insert 1 (Icc 2 m)) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have hrest : (∑ k ∈ Icc 2 m, G k) = remainder m A B δ := by
      unfold remainder
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      dsimp only [G,U]
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      have hS' := (mem_powersetCard.mp hS).2
      have h₂ : 2 ≤ k := (mem_Icc.mp hk).1
      unfold P
      rw [prod_mul_distrib,prod_const,hS']
      rw [show δ^k = δ^2*δ^(k-2) by rw [← pow_add,Nat.add_sub_of_le h₂]]
      ring
    rw [hp,hg,hsplit,sum_insert (by simp),sum_insert (by simp),hg₀,hg₁,hrest]
    ring
  · unfold remainder
    rw [abs_mul,abs_of_nonneg (sq_nonneg δ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ S ∈ (univ : Finset (Fin m)).powersetCard k, MB^k * MA^(m-k) := by
        apply sum_le_sum
        intro S hS
        have hcard := (mem_powersetCard.mp hS).2
        have hc : Sᶜ.card = m-k := by rw [card_compl,Fintype.card_fin,hcard]
        have hBp : (∏ j ∈ S, |B j|) ≤ MB^k := by
          calc
            _ ≤ ∏ j ∈ S, MB := prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hb _)
            _ = _ := by rw [prod_const,hcard]
        have hAp : (∏ j ∈ Sᶜ, |A j|) ≤ MA^(m-k) := by
          calc
            _ ≤ ∏ j ∈ Sᶜ, MA := prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => ha _)
            _ = _ := by rw [prod_const,hc]
        simp only [abs_mul,abs_pow,abs_prod]
        have hδp : |δ|^(k-2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hd
        calc
          _ ≤ 1 * MB^k * MA^(m-k) := by
            gcongr
          _ = _ := by rw [one_mul]
      _ = _ := by simp [sum_const,card_powersetCard,nsmul_eq_mul,mul_assoc]
