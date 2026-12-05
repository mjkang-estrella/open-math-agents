import OMAStatements.S_arxiv_2008_09460

theorem OMA.X_arxiv_2008_09460.cnt_append {N : ℕ} (y x : WithBot ℝ) (ζ : Fin N → WithBot ℝ) :
    (Finset.univ.filter (fun j : Fin (N + 1) => y < OMA.S_arxiv_2008_09460.append x ζ j)).card =
      (Finset.univ.filter (fun i : Fin N => y < ζ i)).card + (if y < x then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [OMA.S_arxiv_2008_09460.append]

theorem OMA.X_arxiv_2008_09460.thresh {N N' : ℕ} (ζ : Fin N → WithBot ℝ) (ζ' : Fin N' → WithBot ℝ)
    (hNN : N ≤ N') (hMT : OMA.S_arxiv_2008_09460.MassTransportLE ζ ζ') (m : WithBot ℝ) :
    (Finset.univ.filter (fun i : Fin N => m ≤ ζ i)).card ≤
      (Finset.univ.filter (fun j : Fin N' => m ≤ ζ' j)).card := by
  classical
  rcases eq_or_ne m ⊥ with hm | hm
  · subst hm
    simp only [bot_le, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
      Fintype.card_fin]
    exact hNN
  · let V : Finset (WithBot ℝ) := (Finset.univ.image ζ ∪ Finset.univ.image ζ').filter (· < m)
    let x : WithBot ℝ := V.sup id
    have hxm : x < m := by
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 hm)]
      intro v hv
      exact (Finset.mem_filter.1 hv).2
    have key : ∀ v, (v ∈ Finset.univ.image ζ ∪ Finset.univ.image ζ') → (x < v ↔ m ≤ v) := by
      intro v hv
      constructor
      · intro hxv
        by_contra hvm
        push Not at hvm
        have hvV : v ∈ V := Finset.mem_filter.2 ⟨hv, hvm⟩
        have : v ≤ x := Finset.le_sup (f := id) hvV
        exact absurd hxv (not_lt.2 this)
      · intro hmv
        exact lt_of_lt_of_le hxm hmv
    have e1 : Finset.univ.filter (fun i : Fin N => m ≤ ζ i) = Finset.univ.filter (fun i => x < ζ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (key (ζ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem ζ (Finset.mem_univ i)))).symm
    have e2 : Finset.univ.filter (fun j : Fin N' => m ≤ ζ' j) = Finset.univ.filter (fun j => x < ζ' j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (key (ζ' j) (Finset.mem_union_right _ (Finset.mem_image_of_mem ζ' (Finset.mem_univ j)))).symm
    rw [e1, e2]
    exact hMT x

open OMA.S_arxiv_2008_09460 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09460.main := by
  classical
  refine ⟨fun N N' ζ ζ' => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨hNN, hMT⟩
    refine ⟨hNN, ?_⟩
    let t : Fin N → Finset (Fin N') := fun i => Finset.univ.filter (fun j => ζ i ≤ ζ' j)
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_mem_eq_inf' hs ζ
        set m := s.inf' hs ζ
        have h1 : s.card ≤ (Finset.univ.filter (fun i : Fin N => m ≤ ζ i)).card := by
          refine Finset.card_le_card (fun i hi => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.inf'_le ζ hi
        have h2 : Finset.univ.filter (fun j : Fin N' => m ≤ ζ' j) ⊆ s.biUnion t := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_biUnion]
          refine ⟨i0, hi0, ?_⟩
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hmin]
          exact hj
        exact h1.trans ((OMA.X_arxiv_2008_09460.thresh ζ ζ' hNN hMT m).trans (Finset.card_le_card h2)))
    refine ⟨f, hf, fun i => ?_⟩
    have := hft i
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · rintro ⟨hNN, κ, hκ, hle⟩
    refine ⟨hNN, fun y => ?_⟩
    refine Finset.card_le_card_of_injOn κ (fun i hi => ?_) (hκ.injOn)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    exact lt_of_lt_of_le hi (hle i)
  · intro N ζ x y
    rw [OMA.X_arxiv_2008_09460.cnt_append]
    omega
  · intro N N' ζ ζ' x x' hMT hxx y
    rw [OMA.X_arxiv_2008_09460.cnt_append, OMA.X_arxiv_2008_09460.cnt_append]
    have := hMT y
    by_cases h1 : y < x
    · have h2 : y < x' := lt_of_lt_of_le h1 hxx
      simp only [h1, h2, if_true]
      omega
    · by_cases h2 : y < x' <;> simp only [h1, h2, if_true, if_false] <;> omega
