import OMAStatements.S_arxiv_1806_02753

open OMA.S_arxiv_1806_02753 Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753.main := by
  intro a b gap _
  let D := max a b - min a b
  have ct (n : ℕ) : (shiftedPairs a gap n ∩ shiftedPairs b gap n).card = n - D := by
    rw [shiftedPairs, shiftedPairs, ← Finset.map_inter, Finset.card_map,
      Finset.Ioc_inter_Ioc, Nat.card_Ioc]
    dsimp [D]
    by_cases h : a ≤ b
    · rw [max_eq_right h, min_eq_left (Nat.add_le_add_right h n), min_eq_left h]
      omega
    · have h' := le_of_not_ge h
      rw [max_eq_left h', min_eq_right (Nat.add_le_add_right h' n), min_eq_right h']
      omega
  have ht : Tendsto (fun n : ℕ => 1 - (D : ℝ) / n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (D : ℝ))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (max D 1)] with n h
  have hD : D ≤ n := (le_max_left _ _).trans h
  have hn : 0 < n := (le_max_right _ _).trans h
  have hr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [ct, Nat.cast_sub hD]
  field_simp
