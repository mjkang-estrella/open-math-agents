import OMAStatements.S_arxiv_2112_04238

open OMA.S_arxiv_2112_04238 Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04238.main := by
  intro n m _ hm
  classical
  let A := (univ : Finset (Fin n)).sigma fun i => (univ.erase i).powersetCard (m-1)
  let B := ((univ : Finset (Fin n)).powersetCard m).sigma fun t => t
  let mark (a : Σ _ : Fin n, Finset (Fin n)) : Σ _ : Finset (Fin n), Fin n :=
    ⟨insert a.1 a.2, a.1⟩
  let forget (a : Σ _ : Finset (Fin n), Fin n) : Σ _ : Fin n, Finset (Fin n) :=
    ⟨a.2, a.1.erase a.2⟩
  have hno (a : Σ _ : Fin n, Finset (Fin n)) (ha : a ∈ A) : a.1 ∉ a.2 := by
    intro hh
    have hb := (mem_powersetCard.mp (mem_sigma.mp ha).2).1 hh
    exact (notMem_erase _ _) hb
  have hmem (a : Σ _ : Fin n, Finset (Fin n)) (ha : a ∈ A) : mark a ∈ B := by
    have hcard := (mem_powersetCard.mp (mem_sigma.mp ha).2).2
    apply mem_sigma.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self ..⟩
    rw [card_insert_of_notMem (hno a ha), hcard]
    omega
  have hinv (a : Σ _ : Fin n, Finset (Fin n)) (ha : a ∈ A) : forget (mark a) = a := by
    rcases a with ⟨i,t⟩
    change (⟨i,(insert i t).erase i⟩ : Σ _ : Fin n, Finset (Fin n)) = ⟨i,t⟩
    rw [erase_insert (hno _ ha)]
  have hsurj (b : Σ _ : Finset (Fin n), Fin n) (hb : b ∈ B) : ∃ a ∈ A, mark a = b := by
    rcases b with ⟨t,i⟩
    have hi : i ∈ t := (mem_sigma.mp hb).2
    have ht : t.card = m := (mem_powersetCard.mp (mem_sigma.mp hb).1).2
    refine ⟨⟨i,t.erase i⟩, mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩
    · rw [card_erase_of_mem hi, ht]
    · change (⟨insert i (t.erase i),i⟩ : Σ _ : Finset (Fin n), Fin n) = ⟨t,i⟩
      rw [insert_erase hi]
  calc
    (∑ i : Fin n, X i * elementary (univ.erase i) (m-1)) =
        ∑ a ∈ A, X a.1 * ∏ j ∈ a.2, X j := by
      simp_rw [elementary, mul_sum]
      dsimp only [A]
      rw [sum_sigma']
    _ = ∑ b ∈ B, ∏ j ∈ b.1, X j := by
      refine sum_bij (fun a _ => mark a) hmem ?_ ?_ ?_
      · intro a ha b hb h
        exact (hinv a ha).symm.trans ((congrArg forget h).trans (hinv b hb))
      · intro b hb
        obtain ⟨a,ha,h⟩ := hsurj b hb
        exact ⟨a,ha,h⟩
      · intro a ha
        change X a.1 * (∏ j ∈ a.2, X j) = ∏ j ∈ insert a.1 a.2, X j
        rw [prod_insert (hno a ha)]
    _ = (m : MvPolynomial (Fin n) ℚ) * elementary univ m := by
      dsimp only [B]
      rw [sum_sigma _ _ (fun b => ∏ j ∈ b.1, X j), elementary, mul_sum]
      apply sum_congr rfl
      intro t ht
      change (∑ _ ∈ t, ∏ j ∈ t, X j) = _
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
